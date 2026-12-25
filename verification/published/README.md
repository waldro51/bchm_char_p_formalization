# Verification of: Finite generation of the canonical ring in characteristic p

The canonical ring of a smooth projective variety of general type over an algebraically closed field of characteristic p > max(5, dim X) is finitely generated.

**Status: Certified by the sandboxed comparator.** The official check accepted a build from scratch.

| Check | Result | Detail | Time | Largest single process memory used | Peak memory, all processes together | Finished (UTC) | Log |
|---|---|---|---|---|---|---|---|
| **Download pinned sources**<br>Stacks and the resolution library are fetched at the exact commits pinned in Git. | ✅ pass | Both libraries are at the pinned commits. | 0 s | 6 MB | 6 MB | 2026-12-24 22:05 | [log](download/log.txt) |
| **Download prebuilt Mathlib**<br>Mathlib comes from its official cache, so this build does not recompile it. | ✅ pass | Downloaded and unpacked. | 10 s | 0.5 GB | 0.6 GB | 2026-12-24 22:05 | [log](mathlib-cache/log.txt) |
| **Versions and statement text match**<br>Versions are the pinned ones, and the unconditional statement is the conditional one without its resolution hypothesis. | ✅ pass | All versions and text comparisons agree. | 0 s | 27 MB | 27 MB | 2026-12-24 22:05 | [log](sources/log.txt) |
| **The resolution theorem fits ours**<br>The resolution statement proved upstream is the one our theorem assumes. No proofs are checked here. | ✅ pass | 4 modules, zero errors. | 6 s | 0.7 GB | 0.7 GB | 2026-12-24 22:05 | [log](interface/log.txt) |
| **Resolution library compiles**<br>Lean accepts the proof of strict log resolution under our Lean and Mathlib versions. | ✅ pass | 13,296 modules, zero errors. | 9 s | 0.9 GB | 0.9 GB | 2026-12-24 22:05 | [log](resolution/log.txt.gz) |
| **Conditional theorem compiles, including Stacks**<br>Lean accepts the canonical ring theorem that assumes resolution. | ✅ pass | 19,895 modules, zero errors. | 16 min 38 s | 9.8 GB | 24.8 GB | 2026-12-24 22:22 | [log](conditional/log.txt) |
| **Unconditional theorem compiles**<br>Lean accepts the theorem with the resolution hypothesis removed. | ✅ pass | 33,192 modules, zero errors. | 3 min 19 s | 7.7 GB | 8.2 GB | 2026-12-24 22:25 | [log](unconditional/log.txt.gz) |
| **Only the three standard axioms, no hidden sorry**<br>The final proof uses no sorry and no added axiom. | ✅ pass | Axioms: propext, Classical.choice, Quot.sound. | 1 min 39 s | 7.5 GB | 7.5 GB | 2026-12-24 22:27 | [log](axioms/log.txt) |
| **The axiom check does catch a sorry**<br>The same check, run on the challenge file with its deliberate gap, reports the gap. | ✅ pass | Axioms: propext, sorryAx, Classical.choice, Quot.sound. | 10 s | 1.9 GB | 2.3 GB | 2026-12-24 22:27 | [log](negative-control/log.txt) |
| **Export the challenge**<br>The trusted statement is written out as raw Lean terms. | ✅ pass | 196,815,466 bytes, sha256 f24a115ea4ecc58b0467965740797a127fcb5cd0290483ab77c10ae0c0438b74 | 18 s | 3.3 GB | 3.3 GB | 2026-12-24 22:28 | [log](export-challenge/log.txt) |
| **Export the proof**<br>The whole proof is written to one file. Others can compare its SHA-256 with their own. | ✅ pass | 12,727,706,117 bytes, sha256 795df5a008fc7e47d5183fdafe37a8850087c98731dd2f0709ce896ee57c5b23 | 13 min 6 s | 35.8 GB | 36.3 GB | 2026-12-24 22:41 | [log](export-solution/log.txt) |
| **Second checker, con-leche, accepts the whole proof**<br>A separate proof checker goes through every declaration in the exported proof, from scratch. | ✅ pass | con-leche: accepted 413544 declarations (--verified) | 2 min 43 s | 10.4 GB | 10.4 GB | 2026-12-24 22:44 | [log](con-leche/log.txt) |
| **Fingerprints of the compiled files**<br>SHA-256 of every compiled module, for comparison with other builds. | ✅ pass | 72,986 files, manifest sha256 d9fabd9e6268792fcfaabfda88b4bbb62fd91d46ce665a14b1dccf1ab49029f5 | 1 min 7 s |  |  | 2026-12-24 22:45 | [log](hashes/log.txt) |
| **The proof proves exactly the challenge**<br>The comparator finds the same statement in the challenge and in the proof, and only the permitted axioms. Run without its sandbox. | ✅ pass | The statements are identical and no other axioms are used. |  |  |  | 2026-12-25 02:42 | [report](statement/report.json) |
| **Lean's own kernel rechecks the whole proof**<br>Lean's kernel goes through the exported proof again, from scratch. It already accepted each file during the build. | ✅ pass | Lean's kernel accepts every declaration in the exported proof. | 3 h 57 min | 20.7 GB | 36.1 GB | 2026-12-25 02:42 | [report](statement/report.json) |
| **Official check: the sandboxed comparator on Linux**<br>From a fresh clone, everything including Mathlib is compiled in a sandbox, then the statement, axioms and proof are checked. This is the certifying run. | ✅ pass | Judgement: accepted. Accepting kernels: Lean default. | 9 h 38 min | 37.7 GB | 39.7 GB | 2026-12-25 12:48 | [log](comparator/log.txt) |

## Machines

- Apple M2 Max, 12 cores, 64 GB of memory, Darwin 24.6.0 arm64. Lean (version 4.37.0-rc1, arm64-apple-darwin24.6.0, commit 0b77e12952ad39077d80d8bd6b66d601f225c321, Release). Commit 8c9fdb9e074c plus uncommitted edits. Source fingerprint d74375ee1702. Checks: download, mathlib-cache, sources, interface, resolution, conditional, unconditional, axioms, negative-control, export-challenge, export-solution, con-leche, hashes, statement, kernel.
- aarch64, 10 cores, 47 GB of memory, Linux 6.8.0-134-generic aarch64. Lean (version 4.37.0-rc1, aarch64-unknown-linux-gnu, commit 0b77e12952ad39077d80d8bd6b66d601f225c321, Release). Commit 10b2f60f0cb0. Source fingerprint d74375ee1702. Checks: comparator.

## Reading this table

- Not finished means that the check was stopped before it gave an answer. It is not a rejection.
- The source fingerprint covers every file except documentation and this tool. If the files change after a check ran, its result is shown as outdated and no longer counts.
- Largest single process memory used is the most physical memory that any one process held at one moment.
- Peak memory, all processes together is the highest sum over all processes running at the same moment, sampled about every 10 seconds. Lean processes share the compiled files they have open, and the sum counts that memory once for each process, so it overstates builds. A short spike can be missed. Neither figure includes swapped-out memory.
- Build times add up all sessions of a resumed build.
- Formal checks show that the proof establishes the formal statement. People still have to judge whether that statement says what is intended.

To repeat the checks, see [verification/README.md](../README.md).
