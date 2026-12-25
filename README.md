# Finite generation of the canonical ring in characteristic p

This repository contains a proof of the following theorem, checked by the
[Lean 4](https://lean-lang.org) proof assistant.

> Let $X$ be a smooth projective variety of dimension $n$ over an algebraically
> closed field of characteristic $p > \max(5, n)$. If $X$ is of general type,
> then its canonical ring $\bigoplus_{m \ge 0} H^0(X, mK_X)$ is finitely generated.

Over the complex numbers this is a theorem of Birkar, Cascini, Hacon and McKernan
([BCHM](https://arxiv.org/abs/math/0610203)). The proof here follows the
manuscript [On the log minimal model program in large characteristic](bchm.tex).

**The formal statement is [CanonicalRingUnconditional.lean](CanonicalRingUnconditional.lean).**
It is 67 lines long and uses only definitions from
[Mathlib](https://github.com/leanprover-community/mathlib4). It is the one file
a reader has to read and judge. Everything else is checked by machine.

## Status: certified

The check has three parts.

- The **challenge** is the statement file above. Its proof is left out, which Lean
  writes as `sorry`.
- The **solution** is [CanonicalRingUnconditionalSolved.lean](CanonicalRingUnconditionalSolved.lean)
  and the roughly 33,000 files it imports, not counting Mathlib.
- Lean's **comparator**, `lake comparator`, decides whether the solution really
  proves the challenge.

On 25 December 2026 the comparator accepted commit `10b2f60`. In that run it

1. compiled all 42,354 files from source inside a sandbox, Mathlib included,
2. confirmed that the solution proves exactly the challenge: the same theorem, with
   every definition it mentions identical all the way down into Mathlib,
3. confirmed that the proof uses only Lean's three standard axioms (`propext`,
   `Quot.sound` and `Classical.choice`), so no `sorry` and no added assumption,
4. had Lean's kernel recheck the complete proof from scratch.

Commits after `10b2f60` change only documentation, recorded results and the
verification tool.

| Check | Result | Machine | Evidence |
|---|---|---|---|
| Official run of the comparator in its sandbox, steps 1 to 4 above | ✅ pass | Linux | [record](verification/published/comparator/record.json), [report](verification/published/comparator/report.json.gz) |
| The same four steps without the sandbox | ✅ pass | Mac | [results](verification/published/README.md) |
| A second, independent checker, con-leche, accepts the whole proof (413,544 declarations) | ✅ pass | Mac | [log](verification/published/con-leche/log.txt) |
| The axiom check does catch a `sorry` when one is there | ✅ pass | Mac | [log](verification/published/negative-control/log.txt) |

**[Full results](verification/published/README.md)** list every check with its
time, memory, log and machine.

## How the proof is put together

| Part | What it provides | Files used |
|---|---|---|
| This repository | The **conditional theorem**: the same statement with one extra hypothesis, strict log resolution of singularities over fields with finite Frobenius. Statement in [CanonicalRingChallenge.lean](CanonicalRingChallenge.lean), proof in [CanonicalRingChallengeSolved.lean](CanonicalRingChallengeSolved.lean) and [BCHM/](BCHM). | 2,251 files |
| [Resolution of singularities](https://www.math.ias.edu/~bhatt/resolutions/), in its [port to Lean 4.37](https://github.com/CBirkbeck/resolutionOfSingularities/pull/10) | A proof of that hypothesis. | 13,295 files |
| [Stacks](https://github.com/AxiomMath/Stacks) | Algebraic geometry beyond Mathlib, used by the conditional proof. | 17,647 files |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | The definitions in the statement and general mathematics. | 9,161 files |

[CanonicalRingUnconditionalSolved.lean](CanonicalRingUnconditionalSolved.lean)
is a single step: it applies the conditional theorem to the resolution theorem.

Stacks and the resolution library are Git submodules, pinned to exact commits.
This repository changes ten of their files. Eight Stacks files have proofs
rewritten so that Lean's kernel checks them with less time and memory. Two more
rename a lemma whose name clashes with one in the resolution library. No
statement changes and no axiom is added. See [INTEGRATION.md](INTEGRATION.md)
and [UNCONDITIONAL.md](UNCONDITIONAL.md), which also lists the exact versions.

## What the certification does not cover

- **Whether the formal statement says what is intended.** That is a judgement for
  people, and the reason the statement is kept short and free of our own definitions.
- **Whether the tools are correct.** The result relies on Lean's kernel, the
  comparator and the Mathlib definitions used in the statement.
- **The conditional theorem on its own.** Its proof was compiled and rechecked as
  part of the certified proof. Its own comparator target has not had a sandboxed
  run. See [COMPARATOR.md](COMPARATOR.md).
- **The broader theorem in [Main.lean](Main.lean).** `BCHM.theorem_1_2` is the
  analogue of BCHM Theorem 1.2 for klt pairs: existence of log terminal models and
  log canonical models, and finite generation. Its proof takes resolution from a
  placeholder, the one `sorry` in this repository's own proofs, in
  [BCHM/Session2/ResolutionExternal.lean](BCHM/Session2/ResolutionExternal.lean).
  It has not been connected to the resolution library or run through the comparator.

## Check it yourself

**Read the statement.** [CanonicalRingUnconditional.lean](CanonicalRingUnconditional.lean)
needs no installation.

**Repeat the certifying run.** It needs Linux with `bubblewrap`, a user other
than root, [elan](https://github.com/leanprover/elan) and Python 3.11 or later.
Ours took under 10 hours with 10 cores, 48 GB of memory and 220 GB of disk.

```sh
git clone --recurse-submodules https://github.com/waldro51/bchm_char_p_formalization.git
cd bchm_char_p_formalization
python3 -B verification/verify.py run sources comparator
```

[verification/](verification/README.md) explains this run, the setting Ubuntu
needs for the sandbox, and the checks that run on macOS without it.

**Check only the conditional theorem.** This skips the resolution library and
uses prebuilt Mathlib. It still compiles a large part of Stacks, which took
about 4 hours on our Mac.

```sh
git submodule update --init --depth 1
lake exe cache get
lake build CanonicalRingChallenge CanonicalRingChallengeSolved
lean --run scripts/compare_canonical.lean
lake env lean -j1 scripts/audit_canonical.lean
```

The comparison checks that both files state the same theorem with the same
resolution definitions. The audit goes through everything the proof depends on
and allows only the three standard axioms.

## Where things are

| Path | Contents |
|---|---|
| [CanonicalRingUnconditional.lean](CanonicalRingUnconditional.lean) | The statement to read |
| [CanonicalRingUnconditionalSolved.lean](CanonicalRingUnconditionalSolved.lean) | Its proof |
| [CanonicalRingChallenge.lean](CanonicalRingChallenge.lean), [CanonicalRingChallengeSolved.lean](CanonicalRingChallengeSolved.lean), [CanonicalProof/](CanonicalProof) | The conditional theorem and its proof |
| [BCHM/](BCHM), [Main.lean](Main.lean) | The formalized argument and the broader theorem |
| [Stacks/](Stacks), [Resolution/](Resolution) | The two pinned libraries and our changes to them |
| [verification/](verification/README.md) | The tool that runs the checks, and the [published results](verification/published/README.md) |
| [UNCONDITIONAL.md](UNCONDITIONAL.md), [COMPARATOR.md](COMPARATOR.md), [INTEGRATION.md](INTEGRATION.md) | Details of the two comparator targets and of the build |
| [bchm.tex](bchm.tex), [PROOF_PLAN.md](PROOF_PLAN.md) | The manuscript and the plan the formalization followed |
