# Verification of: Finite generation of the canonical ring in characteristic p

The canonical ring of a smooth projective variety of general type over an algebraically closed field of characteristic p > max(5, dim X) is finitely generated.

**Status: Compiled and rechecked by con-leche, not yet certified.** Lean compiled the whole proof without errors. A second checker, con-leche, accepted all of it, and it proves exactly the challenge statement.

**Still open:** a full recheck by Lean's own kernel, the official sandboxed check on Linux.

| Check | Result | Detail | Time | Largest process | Finished (UTC) | Log |
|---|---|---|---|---|---|---|
| **Download pinned sources**<br>Stacks and the resolution library are fetched at the exact commits pinned in Git. | ✅ pass | Both libraries are at the pinned commits. | 1 min 34 s | 0.4 GB | 2026-12-24 01:14 | [log](download/log.txt) |
| **Download prebuilt Mathlib**<br>Mathlib comes from its official cache, so this build does not recompile it. | ✅ pass | Downloaded and unpacked. | 1 min 16 s | 0.8 GB | 2026-12-24 01:15 | [log](mathlib-cache/log.txt) |
| **Versions and statement text match**<br>Versions are the pinned ones, and the unconditional statement is the conditional one without its resolution hypothesis. | ✅ pass | All versions and text comparisons agree. | 0 s | 27 MB | 2026-12-24 01:15 | [log](sources/log.txt) |
| **The resolution theorem fits ours**<br>The resolution statement proved upstream is the one our theorem assumes. No proofs are checked here. | ✅ pass | 4 modules, zero errors. | 42 s | 3.6 GB | 2026-12-24 01:16 | [log](interface/log.txt) |
| **Resolution library compiles**<br>Lean accepts the proof of strict log resolution under our Lean and Mathlib versions. | ✅ pass | 13,296 modules, zero errors. | 7 h 48 min | 8.7 GB | 2026-12-24 09:05 | [log](resolution/log.txt.gz) |
| **Conditional theorem compiles, including Stacks**<br>Lean accepts the canonical ring theorem that assumes resolution. | ✅ pass | 19,895 modules, zero errors. | 3 h 48 min | 14.2 GB | 2026-12-24 12:53 | [log](conditional/log.txt.gz) |
| **Unconditional theorem compiles**<br>Lean accepts the theorem with the resolution hypothesis removed. | ✅ pass | 33,192 modules, zero errors. | 3 min 16 s | 7.7 GB | 2026-12-24 12:57 | [log](unconditional/log.txt.gz) |
| **Only the three standard axioms, no hidden sorry**<br>The final proof uses no sorry and no added axiom. | ✅ pass | Axioms: propext, Classical.choice, Quot.sound. | 2 min 25 s | 7.5 GB | 2026-12-24 12:59 | [log](axioms/log.txt) |
| **The axiom check does catch a sorry**<br>The same check, run on the challenge file with its deliberate gap, reports the gap. | ✅ pass | Axioms: propext, sorryAx, Classical.choice, Quot.sound. | 8 s | 1.9 GB | 2026-12-24 12:59 | [log](negative-control/log.txt) |
| **Export the challenge**<br>The trusted statement is written out as raw Lean terms. | ✅ pass | 196,815,466 bytes, sha256 f24a115ea4ecc58b0467965740797a127fcb5cd0290483ab77c10ae0c0438b74 | 17 s | 3.3 GB | 2026-12-24 13:00 | [log](export-challenge/log.txt) |
| **Export the proof**<br>The whole proof is written to one file. Others can compare its SHA-256 with their own. | ✅ pass | 12,727,664,811 bytes, sha256 36ca411d817739793a9a6862c247ca90aa3ea92efd95fd8718b106eebe36ca9d | 13 min 19 s | 35.4 GB | 2026-12-24 13:13 | [log](export-solution/log.txt) |
| **Second checker, con-leche, accepts the whole proof**<br>A separate proof checker goes through every declaration in the exported proof, from scratch. | ✅ pass | con-leche: accepted 413541 declarations (--verified) | 2 min 35 s | 10.4 GB | 2026-12-24 13:16 | [log](con-leche/log.txt) |
| **Fingerprints of the compiled files**<br>SHA-256 of every compiled module, for comparison with other builds. | ✅ pass | 72,986 files, manifest sha256 51abe05ba9f85a727ebec10e73fc2018c132d2d77d635e8bd8e5d92425e48de7 | 1 min 7 s |  | 2026-12-24 15:50 | [log](hashes/log.txt) |
| **The proof proves exactly the challenge**<br>The comparator finds the same statement in the challenge and in the proof, and only the permitted axioms. Run without its sandbox. | ✅ pass | The statements are identical and no other axioms are used. |  |  | 2026-12-24 15:49 | [report](statement/report.json) |
| **Lean's own kernel rechecks the whole proof**<br>Lean's kernel goes through the exported proof again, from scratch. It already accepted each file during the build. | ⏸ not finished | Stopped by hand after 2.5 hours. About 83 minutes in, one declaration drove memory from 17 GB to 60 GB, counting swap, on this 64 GB machine. It had not finished an hour later. Nothing was rejected. | 2 h 32 min | 39.4 GB | 2026-12-24 15:49 | [report](statement/report.json) |
| **Official check: the sandboxed comparator on Linux**<br>From a fresh clone, everything including Mathlib is compiled in a sandbox, then the statement, axioms and proof are checked. This is the certifying run. | ○ not run |  |  |  |  |  |

## Machines

- Apple M2 Max, 12 cores, 64 GB of memory, Darwin 24.6.0 arm64. Lean (version 4.37.0-rc1, arm64-apple-darwin24.6.0, commit 0b77e12952ad39077d80d8bd6b66d601f225c321, Release). Commit 6094f7254544 plus uncommitted edits. Source fingerprint 734b7d9a1d03. Checks: download, mathlib-cache, sources, interface, resolution, conditional, unconditional, axioms, negative-control, export-challenge, export-solution, con-leche, hashes, statement, kernel.

## Reading this table

- Not finished means that the check was stopped before it gave an answer. It is not a rejection.
- The source fingerprint covers every file except documentation and this tool. If the files change after a check ran, its result is shown as outdated and no longer counts.
- Largest process is the most physical memory any single process held. Swapped-out memory is not included. Build times add up all sessions of a resumed build.
- Formal checks show that the proof establishes the formal statement. People still have to judge whether that statement says what is intended.

To repeat the checks, see [verification/README.md](../README.md).
