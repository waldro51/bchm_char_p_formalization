"""Generate the five file assignments and their theorem lists from the proof plan."""

import argparse
from collections import Counter, defaultdict

from proof_plan import ROOT, TIERS, decomposition, read_rows, require


# The order within each group puts the recorded helpers before their conclusions.
GROUPS = [
    ("Numerical geometry, boundedness and short curves",
     "Cone Numerical Intersection BoundedSteps Bounded SystemsSteps Systems "
     "GenericFibreSteps GenericFibre BendBreakSteps BendBreak ShortCurve"),
    ("Resolution, adjunction and comparison",
     "Resolution Foundations Adjunction Dilution ComparisonStages Comparison"),
    ("Divisors, valuations and flips",
     "Divisors ValuationsSteps Valuations GraphsSteps GraphsSpread Graphs"),
    ("Directed termination, effective models and base point freeness",
     "Applications GeographySteps DirectedSteps ExceptionalSteps Steps Directed Strata "
     "Scaling Effective BasePointFreeStages BasePointFree"),
    ("Nef reduction, nonvanishing and final assembly",
     "NefReductionSteps Moving FibreSeparation Quotient NefReduction NumericalDescent "
     "FixedParts LimitSteps DropBase Nonvanishing Bridge InductionSteps Induction Main"),
]
WEIGHTS = {"routine": 1, "standard": 2, "hard": 4, "research": 6, "frontier": 8}


def assignments(rows):
    by_file = defaultdict(list)
    for row in rows.values():
        by_file[row.lean].append(row)
    groups = []
    position = {}
    for i, (title, files) in enumerate(GROUPS, 1):
        group = []
        for name in files.split():
            path = "Main.lean" if name == "Main" else f"BCHM/{name}.lean"
            require(path in by_file, f"Empty or repeated assignment for {path}")
            for row in sorted(by_file.pop(path), key=lambda r: r.line):
                position[row.key] = (i, len(group))
                group.append(row)
        groups.append((title, group))
    require(not by_file, f"Unassigned files: {sorted(by_file)}")
    for row in rows.values():
        for parent in row.supports:
            i, here = position[row.key]
            j, there = position[parent]
            require(i == j and here < there, f"Place {row.key} before {parent} in the same session")
    require(groups[-1][1][-1].key == "target", "Keep the frozen target last")
    return groups


def detail(i, title, group):
    lines = [f"# Session {i} · {title}", "",
             f"[All sessions](../PROOF_SESSIONS.md) · [Proof plan](../PROOF_PLAN.md) · "
             f"{len(group)} statements", "",
             "The numbers give a suggested order within this session. The final column lists "
             "the numbered supporting statements recorded in the proof plan. Other prerequisites "
             "may come from another session."]
    numbers = {row.key: n for n, row in enumerate(group, 1)}
    steps = defaultdict(list)
    for row in group:
        for parent in row.supports:
            steps[parent].append(numbers[row.key])
    previous = None
    for row in group:
        if row.lean != previous:
            previous = row.lean
            lines.extend(["", f"## [{row.lean}](../{row.lean})", ""])
            if row.key == "target":
                lines.extend(["Reserve this proof for final integration after the five sessions "
                              "merge and the target is unfrozen. Preserve its statement.", ""])
            lines.extend(["| # | Lean theorem | Model | Effort | Supporting statements |",
                          "|---:|---|---|---|---|"])
        model, effort, _ = TIERS[row.tier]
        refs = ", ".join(map(str, steps[row.key])) or "—"
        lines.append(f"| {numbers[row.key]} | [`{row.name}`](../{row.lean}#L{row.line}) "
                     f"| `{model}` | {effort} | {refs} |")
    return "\n".join(lines) + "\n"


def overview(groups, links):
    total = sum(len(group) for _, group in groups)
    lines = ["# Five parallel proof sessions", "",
             f"Each of the **{total} proofs** belongs to one session. Open a session for the "
             "full Lean names, source links, recommended models and effort levels.", "",
             "| Session | Proofs | Low | Medium | Sol high | Astra high | Xhigh | Points |",
             "|---|---:|---:|---:|---:|---:|---:|---:|"]
    for i, (title, group) in enumerate(groups, 1):
        counts = Counter(row.tier for row in group)
        score = sum(counts[t] * w for t, w in WEIGHTS.items())
        cells = " | ".join(str(counts[t]) for t in WEIGHTS)
        lines.append(f"| [{i} · {title}](sessions/{i}.md) | {len(group)} | {cells} | {score} |")
    lines.extend(["",
        "The five effort columns follow the [proof plan](PROOF_PLAN.md#model-and-effort-recommendations). "
        "Reading left to right, the columns carry 1, 2, 4, 6 and 8 points per statement. "
        "The points estimate relative workload.", "",
        "## File ownership", "",
        "Names below refer to whole files in `BCHM/`, except for `Main.lean` at the project root.", ""])
    for i, (_, files) in enumerate(GROUPS, 1):
        lines.append(f"{i}. " + ", ".join(f"`{name}`" for name in files.split()) + ".")
    lines.extend(["", "## Coordination", "",
        f"- All {links} recorded support links stay within a session. Other mathematical "
        "dependencies cross sessions. Coordinate changes to shared definitions in "
        "[Basic](BCHM/Basic.lean) and [Types](BCHM/Types).",
        "- Session 5 should prioritize the identity quotient for Session 1’s short-curve "
        "argument. Keep it independent of nonvanishing.",
        "- Session 5 owns the final proof in [Main.lean](Main.lean). Keep the target frozen "
        "during parallel work and use the [integration plan](PROOF_PLAN.md#order-of-work) after merging.",
        "", "Regenerate the lists with `python3 -B scripts/proof_sessions.py`. Add `--check` to verify them."])
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    rows, target, _, _ = read_rows(False)
    decomposition(rows)
    rows[target.key] = target
    groups = assignments(rows)
    links = sum(len(row.supports) for row in rows.values())
    docs = {"PROOF_SESSIONS.md": overview(groups, links)}
    for i, (title, group) in enumerate(groups, 1):
        docs[f"sessions/{i}.md"] = detail(i, title, group)
    for name, content in docs.items():
        path = ROOT / name
        if args.check:
            require(path.is_file() and path.read_text() == content, f"Regenerate {name}")
        else:
            path.parent.mkdir(exist_ok=True)
            path.write_text(content)
    print(f"{len(rows)} statements, {len(set(r.lean for r in rows.values()))} files, "
          f"{len(groups)} sessions, {links} internal support links")


if __name__ == "__main__":
    main()
