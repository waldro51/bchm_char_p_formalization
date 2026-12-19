"""Index the Lean proof obligations against the manuscript and the dependency audit."""
import argparse
import bisect
import hashlib
import re
import subprocess
import tempfile
from collections import Counter
from dataclasses import dataclass
from graphlib import CycleError, TopologicalSorter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PLAN = ROOT / "PROOF_PLAN.md"
TIERS = {
    "routine": ("gpt-6-luna", "low", "rearrangement, projection or a direct application"),
    "standard": ("gpt-6.2-sol", "medium", "local algebra, finite sums or a short chain of applications"),
    "hard": ("gpt-6.2-sol", "high", "multiple mathematical interfaces or substantial Lean bookkeeping"),
    "research": ("gpt-6.3-astra", "high", "geometric argument needing new supporting lemmas"),
    "frontier": ("gpt-6.3-astra", "xhigh", "check hypotheses and assemble the most involved arguments"),
}
# Keep these separate from manuscript labels. A named source may have several uses.
AUDIT = [
    ("Accepted resolution input", "Res res:support"),
    ("Hacon–Witaszek 2.1", "HW4.2.1"),
    ("Hacon–Witaszek 2.2", "HW4.2.2"),
    ("Waldron 2.7", "Wal3 adj:marks adj:ambient"),
    ("Tanaka on surfaces 4.11", "TanS"),
    ("Tanaka on perturbation 1", "TanP pre:dilution"),
    ("Lazarsfeld–Mustaţă 3.5", "LM"),
    ("van den Dries–Schmidt §§1–2", "vdDS"),
    ("Blickle–Böckle 2.14", "BB"),
    ("Keeler 1.5 and 5.19", "Kee"),
    ("Tanaka on inseparability 1.1", "TanI tani:conductor"),
    ("Cascini–Tanaka–Xu 5.3, bigness", "CTX5.3:big"),
    ("Cascini–Tanaka–Xu 2.9 and 5.3, geometry", "CTX2.9 nr:smoothNull"),
    ("Cascini–Tanaka–Xu 5.3, length", "CTX5.3:length CTX5.3"),
    ("Cascini–Tanaka 2.11(3) and (4)", "CT:2.11(3) CT:2.11(4)"),
    ("Cascini–Tanaka 2.17", "CT:2.17"),
    ("Cascini–Tanaka 1.2", "CT:1.2"),
    ("Kleiman 6.3 and Cossec–Dolgachev–Liedtke 0.9.17", "Kle6.3 CDL0.9.17 nr:torsion"),
    ("Cutkosky 2.4", "Cut"),
]
STACKS = [
    ("07QS", "stacks:07QS Res"),
    ("0806", "stacks:0806 res:support"),
    ("0B5A", "cmp:surface"),
    ("0AX4", "cmp:surface-trace tani:conductor"),
    ("0AWH", "found:lowestDuality budget:localize"),
    ("054Q", "stacks:054Q"),
    ("0559", "stacks:0559"),
    ("0815", "stacks:0815"),
    ("0G4F", "stacks:0G4F"),
]
DECL = re.compile(r"^-- @proof (\S+) \| (\d+) \| (\w+)\s*/--\s*((?:(?!-/).)+?)\s*-/\s*"
                  r"(?P<start>theorem) (?P<name>\S+)", re.M | re.S)
NAMED = re.compile(r"\\begin\{(theorem|lemma|proposition|corollary)\}(.*?)\\end\{\1\}", re.S)


def require(test, message):
    if not test:
        raise SystemExit(message)


@dataclass(frozen=True)
class Row:
    key: str
    source: int
    tier: str
    doc: str
    lean: str
    line: int
    name: str
    supports: tuple = ()

    def link(self):
        return f"[`{self.name}`]({self.lean}#L{self.line})"


def namespace(src):
    stack = []
    for op, name in re.findall(r"^(namespace|end) ([\w.]+)$", src, re.M):
        if op == "namespace":
            stack.append(name)
        elif stack and stack[-1] == name:
            stack.pop()
    return ".".join(stack)


def read_rows(initial):
    main = (ROOT / "Main.lean").read_bytes()
    digest = hashlib.sha256(main).hexdigest()
    require((ROOT / "Main.lean.sha256").read_text().split() == [digest, "Main.lean"],
            "Main.lean differs from its frozen checksum")
    require("max 5 (topologicalKrullDim X.S) < p" in main.decode(), "Unexpected bound")
    start = main.decode().index("theorem theorem_1_2")
    target = Row("target", 96, "standard",
                 "Over an algebraically closed field with p greater than both five and the dimension, "
                 "the klt pair in either big case has a log terminal model. A big adjoint also "
                 "has a log canonical model. A rational Cartier adjoint has finitely generated "
                 "full rounded relative algebra.", "Main.lean", main.decode()[:start].count("\n")+1, "BCHM.theorem_1_2")
    tex = (ROOT / "bchm.tex").read_text()
    lines = tex.splitlines()
    sections = [(i, m[1]) for i, line in enumerate(lines, 1)
                if (m := re.match(r"\\section\{([^}]+)\}", line))]
    labels = {}
    for result in NAMED.finditer(tex):
        label = re.search(r"\\label\{([^}]+)\}", result[2])
        require(label and label[1] not in labels, f"Missing or repeated label near {result[0][:60]}")
        labels[label[1]] = tex.count("\n", 0, result.start())+1
    require(len(labels) == 64 and len(sections) == 23, "Check the changed manuscript structure")
    rows = {}
    for f in sorted((ROOT / "BCHM").rglob("*.lean")):
        s = f.read_text()
        require(not re.search(r"\btheorem_1_2\b|^\s*(axiom|opaque|admit)\b", s, re.M),
                f"{f} refers to the frozen conclusion or contains an untracked assumption")
        found = list(DECL.finditer(s))
        require(len(found) == s.count("-- @proof") == len(re.findall(r"^(?:theorem|lemma) ", s, re.M)),
                f"Missing or misformatted statement, comment or metadata in {f}")
        if initial:
            require(len(found) == len(re.findall(r":= by\s+sorry\s*$", s, re.M)) == s.count("sorry"),
                    f"Expected a single open proof per theorem in {f}")
        annotated = 0
        for m in found:
            key, source, tier, doc, _, name = m.groups()
            pos = m.start("start")
            require(tier in TIERS and key not in rows, f"Bad tier or repeated key {key}")
            require(0 < int(source) <= len(lines) and len(doc.split()) >= 5, f"Check {key}")
            prev = s[:m.start()].splitlines()[-1:]
            parents = ()
            if prev and prev[0].startswith("-- @supports "):
                parents = tuple(prev[0].split()[2:])
                require(parents and len(set(parents)) == len(parents), f"Check parents of {key}")
                annotated += 1
            # For labelled results the opening line in the TeX file is authoritative.
            rows[key] = Row(key, labels.get(key, int(source)), tier, " ".join(doc.split()),
                            f.relative_to(ROOT).as_posix(), s.count("\n", 0, pos)+1,
                            namespace(s[:pos])+"."+name, parents)
        require(annotated == s.count("-- @supports"), f"Misplaced support link in {f}")
    require(len({r.name for r in rows.values()}) == len(rows), "Duplicate Lean name")
    tags = set(re.findall(r"^\| \[([A-Z0-9]{4})\]\(https://stacks.math.columbia.edu/tag/",
                          (ROOT / "EXTERNAL_DEPENDENCIES.md").read_text(), re.M))
    require(tags == {tag for tag, _ in STACKS}, "Review the Stacks tag list")
    uses = re.findall(r"^\| \[.*?\]\(#", (ROOT / "MINIMAL_DEPENDENCIES.md").read_text(), re.M)
    require(len(uses) == len(AUDIT)-1, "Review the external use list")
    expected = set(labels) | {key for _, keys in AUDIT + STACKS for key in keys.split()}
    require(expected <= rows.keys(), f"Missing results {sorted(expected - rows.keys())}")
    return rows, target, labels, sections


def decomposition(rows):
    children = {key: [] for key in rows}
    imports = {path: set((ROOT / path).read_text().splitlines()) for path in {r.lean for r in rows.values()}}
    for key, row in rows.items():
        for parent in row.supports:
            require(parent in rows, f"Unknown parent {parent} of {key}")
            owner = rows[parent]
            if owner.lean == row.lean:
                require(row.line < owner.line, f"Move {key} before {parent}")
            else:
                module = Path(row.lean).with_suffix("").as_posix().replace("/", ".")
                require(f"public import {module}" in imports[owner.lean],
                        f"{owner.lean} must import {module} for {key} to support {parent}")
            children[parent].append(key)
    try:
        TopologicalSorter(children).prepare()
    except CycleError as exc:
        raise SystemExit(f"Circular support links: {exc.args[1]}") from exc
    missing = [k for k in rows if rows[k].tier == "frontier" and len(children[k]) < 2]
    require(not missing, f"Still need to split {missing}")
    # Follow the manuscript between independent arguments, retaining child-first order.
    indexed = {}

    def add(key):
        if key in indexed or not children[key]:
            return
        steps = sorted(children[key], key=lambda k: (rows[k].source, k))
        for step in steps:
            add(step)
        indexed[key] = steps

    for key in sorted(rows, key=lambda k: (rows[k].source, k)):
        if not rows[key].supports:
            add(key)
    return indexed


def check_lean(rows):
    """Load every module together and ask Lean to resolve the names in the index."""
    files = sorted((ROOT / "BCHM").rglob("*.lean"))
    modules = [".".join(f.relative_to(ROOT).with_suffix("").parts) for f in files]
    imports = "".join(f"import {module}\n" for module in modules)
    with tempfile.TemporaryDirectory() as d:
        test = Path(d) / "CheckPlan.lean"
        test.write_text(imports + "".join(f"#check @{r.name}\n" for r in rows))
        run = subprocess.run(["lake", "env", "lean", str(test)], cwd=ROOT,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if run.returncode:
            errors = [line for line in run.stdout.splitlines() if "error" in line]
            raise SystemExit("\n".join(errors) or run.stdout[-1200:])

def render(rows, target, labels, sections):
    counts = Counter(r.tier for r in rows.values())
    parts = decomposition(rows)
    helpers = sum(bool(r.supports) for r in rows.values())
    parents = sum(not rows[k].supports for k in parts)
    links = sum(map(len, parts.values()))
    locations = [s[0] for s in sections]
    content = [f"""# Proof plan for BCHM Theorem 1.2 in positive characteristic

The frozen goal is {target.link()} over an algebraically closed field with **p > max(5, dim X)**.
The plan has **{len(rows)} intermediate statements**, including **{len(labels)} labelled results** from
[the local manuscript](bchm.tex). The frozen theorem has its own entry below.
Every linked declaration has a plain-language comment above it.

This is a statement inventory. The proof bodies are open. Matching a label and typechecking a statement
leave the mathematical translation and its sufficiency for downstream proofs to be verified.
The [second pass](#second-pass) breaks the longer arguments into **{helpers} supporting statements**.
The original conclusions remain available as assembly steps.

## Order of work

1. Start with [the definitions](BCHM/Basic.lean), [divisors](BCHM/Divisors.lean), [resolution](BCHM/Resolution.lean),
   [numerical classes](BCHM/Numerical.lean), [intersection theory](BCHM/Intersection.lean) and [shared foundations](BCHM/Foundations.lean).
   Use the allowed resolution development to prove the interface. Its source is not imported by this scaffold.
2. Start the induction in dimensions zero and one. At dimension n, use the lower-dimensional assertions
   over **all** algebraically closed fields of that characteristic. See [the induction package](BCHM/Induction.lean).
3. Prove directed special termination on strata in §4. Use §§5–7 in dimensions below n.
   Continue with the comparison and two-component arguments in §§8–11, then the floor contractions,
   inversion, valuations and prime flip in §§12–17.
4. Use §§18–19 to obtain extraction, the cone theorem and strict models for adjoints
   numerically equivalent to effective divisors.
   The short-curve argument here needs the point estimate and the geometric quotient construction early.
   Prove the quotient for the identity sequence independently of nonvanishing to avoid a cycle.
5. Prove general flips over birational bases, then §20 using only lower-dimensional connectedness.
   Finish §21 connectedness, §22 nonvanishing and the §1 argument including all residue classes.
   Complete §23 scaling to carry the induction forward. [The endpoint statement](BCHM/Scaling.lean)
   includes the fibre type case used in the induction. Main retains just the two big cases.
6. Finish with {rows['close:induction'].link()} and {rows['close:project'].link()}. While Main is frozen,
   the intermediate modules import its definitions via Basic. They must never use the admitted theorem.
   At final integration move the declarations preceding the target into a common definitions module,
   have Basic import that module and import the completed proofs into Main. Preserve the target type.
   Run `#print axioms BCHM.theorem_1_2` after removing the final admission.

## How to read the dependencies

The [shared definitions](BCHM/Types) allow the original theorem files to import the supporting
statements. Additional proof dependencies will emerge during formalization.
In particular the lower-dimensional uses in §§4–22 need to be arranged
under the induction hypothesis before proving their unrestricted versions. Keep these calls
separate from the current-dimensional outputs to prevent circular proofs.

The §5 trace and descent statements separate the geometric data from the local calculations.
Constructing those data is part of the degree-bound proof. The §22 sequence arguments use
very general closed fibres over an uncountable field. Descent back to the given algebraically
closed field is part of the application. The §18 argument asks for a single short rational
curve and uses the fixed-line-bundle method in [BendBreak](BCHM/BendBreak.lean).

## Model and effort recommendations

Choose the indicated model for a first attempt after the prerequisites exist. These are estimates
based on proof structure. There are no measured prices or success rates for this project.
Keep the Lean context small by building the module under work. Use the least expensive suitable
model for each isolated calculation. On a failed attempt, record the first missing lemma or mismatch,
split that step off and retry locally. Reserve the highest effort for mathematical decisions
that survive this check. A large theorem should first receive a proof outline and smaller obligations.

| Model | Effort | Intermediate count | Typical work |
|---|---|---:|---|"""]
    for tier, (model, effort, work) in TIERS.items():
        content.append(f"| `{model}` | {effort} | {counts[tier]} | {work} |")
    content.append(f"""
## Second pass

The second pass breaks down **{parents} original statements**. Each of the
**{counts['frontier']} highest-effort statements** has at least two direct supporting statements.
The table records **{links} links** from steps to conclusions. When a step
has its own row, that row appears earlier. Shared steps count once in the inventory.
The index checks that these links are acyclic and that each supporting theorem
is available before its conclusion, either earlier in the same file or by direct
import. The links describe intended uses. Lean will check the deductions as the
proofs are filled in.

The section links jump to the detailed inventory. The counts follow the source
line of each statement, so a step can appear in a different section from its conclusion.

| Section | Original statements split | New supporting statements |
|---|---:|---:|""")
    parent_counts = Counter(bisect.bisect_right(locations, rows[key].source)
                            for key in parts if not rows[key].supports)
    step_counts = Counter(bisect.bisect_right(locations, row.source)
                          for row in rows.values() if row.supports)
    for i, (_, title) in enumerate(sections, 1):
        content.append(f"| [§{i} {title}](#inventory-{i}) | {parent_counts[i]} | {step_counts[i]} |")
    content.append("""
### Supporting lemmas by conclusion

| Section | Conclusion | Supporting statements |
|---|---|---|""")
    for key, steps in parts.items():
        row = rows[key]
        section = bisect.bisect_right(locations, row.source)
        links = ", ".join(rows[step].link() for step in steps)
        content.append(f"| §{section} | {row.link()} | {links} |")
    content.append("""
## Audited external results

These rows link each [audited use](MINIMAL_DEPENDENCIES.md) to its project-specific statement.
Some use narrower arguments from the [proof audit](PROOF_DEPENDENCIES.md) and the
[nef reduction audit](NEF_REDUCTION.md). The [Stacks inventory](EXTERNAL_DEPENDENCIES.md#every-stacks-tag-cited-explicitly)
lists existing results to reuse. They have no new admissions here for the library results themselves.
The plan includes the specializations to the project's definitions.

| Input | Lean statements |
|---|---|""")
    for title, keys in AUDIT:
        content.append(f"| {title} | {', '.join(rows[key].link() for key in keys.split())} |")
    content.append("""
### Stacks applications

The tags refer to the original Stacks results. The right column lists the project statements
that use the result or specialize it. In particular the flattening argument uses the
scheme version [081R](https://stacks.math.columbia.edu/tag/081R) of the cited sheaf result.

| Tag | Application |
|---|---|""")
    for tag, keys in STACKS:
        names = ", ".join(rows[key].link() for key in keys.split())
        content.append(f"| [{tag}](https://stacks.math.columbia.edu/tag/{tag}) | {names} |")
    content.append("""
## Statement inventory

The links in the first column go to Lean. The source column links to the statement or location
of use in the manuscript. Bold source labels designate the numbered results. Other identifiers
index supporting arguments. This table follows manuscript order. The order of proof is given above.
""")
    titles = ["Target and conventions"] + [s[1] for s in sections]
    current = -1
    for row in sorted([target, *rows.values()], key=lambda r: (r.source, r.key)):
        section = bisect.bisect_right(locations, row.source)
        if current != section:
            current = section
            prefix = f"§{section} " if section else ""
            content.extend([f'\n<a id="inventory-{section}"></a>\n',
                            f"### {prefix}{titles[section]}\n",
                            "| Statement | Source | Model | Effort | Plain text |",
                            "|---|---|---|---|---|"])
        model, effort, _ = TIERS[row.tier]
        src = f"[{row.key}](bchm.tex#L{row.source})"
        if row.key in labels:
            src = f"**{src}**"
        doc = row.doc.replace("|", "&#124;").replace("<", "&lt;")
        content.append(f"| {row.link()} | {src} | `{model}` | {effort} | {doc} |")
    content.append("""
## Maintaining the plan

Regenerate with `python3 scripts/proof_plan.py` after changes to the indexed statements.
Use `python3 scripts/proof_plan.py --check` to verify the frozen checksum, labels, audit keys,
comments, support links and generated table. Add a line `-- @supports key1 key2` immediately
above a step's `-- @proof` line to link it to one or more conclusions.
After `lake build`, add `--lean` to check all names in one Lean import.
The optional `--initial` flag checks that the initial scaffold contains one `sorry` per theorem.
Drop that flag when filling in proofs. Update the freeze check only when the target file is unlocked.
""")
    return "\n".join(content)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--initial", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    rows, target, labels, sections = read_rows(args.initial)
    markdown = render(rows, target, labels, sections)
    if args.check:
        require(PLAN.is_file() and PLAN.read_text() == markdown, "Regenerate PROOF_PLAN.md")
    else:
        PLAN.write_text(markdown)
    if args.lean:
        check_lean([target, *rows.values()])
    print(f"{len(rows)} intermediate statements, {sum(bool(r.supports) for r in rows.values())} "
          f"supporting statements, {sum(len(r.supports) for r in rows.values())} links, "
          f"{len(labels)} labelled results, "
          f"{len(AUDIT)-1} audit rows plus resolution, {len(STACKS)} Stacks tags, 1 frozen target")


if __name__ == "__main__":
    main()

