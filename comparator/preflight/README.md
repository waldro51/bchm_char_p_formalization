# Small checks before the unconditional run

Run from the Git repository root with Python 3.11+. The two compiler tests
are independent. Neither needs the Stacks or resolution submodule when
using the commands below. No test here certifies the mathematical result.

## 1. Check the pins and sources without Lean

```sh
python3 -I -B comparator/preflight/test_preflight.py -v
python3 -I -B comparator/preflight/sample.py --fetch
```

The first command tests the Python runners offline with simulated comparator
reports and compiler calls. The second checks the repository pins and
theorem wiring, fetches seven Lean source files from the pinned commit,
checks their [hashes](sample.sha256), and reconstructs the resolution
challenge in memory. Omit `--fetch` to use an initialized resolution
submodule. A missing or changed file stops the check.

## 2. Check the Linux comparator without Mathlib

On the intended non-root Linux host with the pinned Lean toolchain installed
via elan, Git and working `bubblewrap`, run

```sh
python3 -I -B comparator/preflight/smoke.py --run
```

[smoke.py](smoke.py) runs three isolated Lean-core projects in temporary
directories. Each uses a local package with its outputs under the root
`.lake`, a conditional theorem in a module, and a solution with legacy
imports. It parses the sandboxed comparator's JSON report.

| Case | Required outcome |
| --- | --- |
| Valid application using `type_of%` | The default Lean kernel accepts it. |
| Imported proof contains `sorry` | Statement comparison succeeds and the axiom check rejects `sorryAx`. |
| Same theorem name with a different type | Statement comparison rejects the theorem. |

A missing sandbox, compilation error, or unrelated rejection fails the test.
If this fails, investigate the host or comparator setup before allocating
resources for Mathlib.

## 3. Test actual ported proofs with prebuilt Mathlib

Use an isolated build host without credentials. The sample runs upstream
Lean directly and can execute metaprograms. It requires the exact Mathlib
and transitive dependency checkouts in the root manifest, with prebuilt
artifacts. To reuse a prepared checkout, point `--packages` at its
`.lake/packages` directory. The default is the repository's `.lake/packages`.

```sh
python3 -I -B comparator/preflight/sample.py --fetch --compile
```

If the host has no cache, preparation is a separate, potentially large
download. The existing small [Mathlib project](../statement-diff/new/lakefile.toml)
uses the same pins. On the build host only, these commands fetch dependencies,
build the cache helper if needed, and use that cache for the sample.

```sh
(cd comparator/statement-diff/new && lake exe cache get)
python3 -I -B comparator/preflight/sample.py --fetch --compile \
  --packages comparator/statement-diff/new/.lake/packages
```

[sample.py](sample.py) verifies the dependency revisions and looks for
`Mathlib.olean` before invoking Lean. It runs at most ten single-file
invocations, serially with `-j1`, in a temporary directory. There is no
Lake build step in the script. Missing imports fail instead of triggering a
dependency build. Loading all of Mathlib still requires substantial memory.

1. Compile upstream `Statements` and both canonical ring challenges.
2. Run [ResolutionInterface.lean](../../ResolutionInterface.lean). Both
   the resolution propositions and the type obtained by applying the
   conditional theorem to a hypothetical resolution proof must agree by
   `rfl`. The challenges intentionally contain placeholders.
3. Check six actual proof modules changed in the rc2 port. A source import
   scan found these six in the dependency closure of `ResolutionInt` with
   only Mathlib imports. They cover changes involving algebra equivalences,
   field extensions, block matrices and étale algebras. They are a targeted
   sample. Their success cannot predict a failure rate for deeper proofs.

Stop on any failure. The first failing filename identifies the dependency
or proof to inspect. Even if all pass, the Stacks imports, full resolution
proof and comparator's stricter equality checks remain for the
[full run](../../UNCONDITIONAL.md#later-verification-on-a-build-machine).
