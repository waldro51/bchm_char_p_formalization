# Running the checks and sharing the evidence

`verify.py` runs each check, records how it went, and writes one results page
with a row per check: result, time, largest process, log and hashes. The layout
follows [Andrew Sutherland's verification page](https://math.mit.edu/~drew/grh/)
for the Lean proof of the Riemann hypothesis. It needs Python 3.11+, elan and Git.

```sh
python3 -B verification/verify.py list             # every check and its state
python3 -B verification/verify.py run download mathlib-cache sources interface
python3 -B verification/verify.py run resolution   # the resolution library, about 8 hours
python3 -B verification/verify.py run all          # whatever has not passed yet
python3 -B verification/verify.py publish          # redacted copy to share
```

While a check runs, open `verification/runs/index.html`. It shows progress,
memory, disk space, the slowest modules and any errors, and reloads itself.

## What it does during a build

- **Resumes.** Run the same command again after a stop. Lake keeps finished modules.
- **Stops safely** below 20 GB of free disk or 2 GB of free memory. Change this
  with `--min-disk` and `--min-memory`. `--threads` sets the number of Lean threads.
- **Deletes Lake's `.setup.json` files** once their module has compiled. They take
  several MB per module and could fill the disk. Lake does not need them again.
- **Limits the code being compiled on macOS**: no network, no writing outside this
  project, no reading of SSH or cloud keys. The two download checks are exempt.
  On Linux there is no such limit except in the comparator run, so use an
  isolated machine.

## What the results mean

A result counts only for the exact sources it was run on. After any change
other than documentation, earlier results show as outdated.

| Status | Meaning |
|---|---|
| Compiled, not yet rechecked | Lean accepts the theorem, and it uses only the three standard axioms. |
| Compiled and rechecked by con-leche, not yet certified | `con-leche` also accepts the whole exported proof, and its statement matches the challenge. The comparator ran without its sandbox. |
| Compiled and rechecked twice, not yet certified | Lean's own kernel has gone through the whole exported proof again too. |
| Certified by the sandboxed comparator | The full comparator accepted a build from scratch on Linux. |

"Not finished" means that a check was stopped before it gave an answer. If you
end one yourself, say why. The page then shows your reason, and the original
record stays as it is. A finished check cannot be changed this way.

```sh
python3 -B verification/verify.py stopped kernel "Out of memory."
```

## The certifying run

It is never part of `run all`. On Linux with `bubblewrap`, not as root, in a
fresh clone with submodules and no `.lake`:

```sh
python3 -B verification/verify.py run sources comparator
```

It recompiles Mathlib too. Our run of 2026-12-25 took 9 h 39 min in an Ubuntu 24.04
virtual machine with 10 cores and 48 GB of memory, on a 64 GB Mac. Compiling took
4 h 37 min and Lean's kernel recheck, the last step, most of the final 4 h 45 min.
The largest process used 38 GB and all processes together up to 40 GB. The setup
files are not deleted during this run, so allow about 220 GB of disk.

Ubuntu 24.04 blocks the sandbox by default. Its package `apparmor-profiles` has a
profile that allows it for `bwrap` alone:

```sh
sudo cp /usr/share/apparmor/extra-profiles/bwrap-userns-restrict /etc/apparmor.d/
sudo apparmor_parser -r /etc/apparmor.d/bwrap-userns-restrict
```

To show the result with the others, copy
`verification/runs/sources` and `verification/runs/comparator` into the same
folder of the main checkout, at the same commit, and run `report`.

## Sharing

`publish` writes `verification/published/` with the table, a web page, the logs
and `SHA256SUMS`. It replaces the project path, home folder, user name and host
name. It commits and uploads nothing, so read the folder before sharing it.
The copy in this repository holds the certifying run of 2026-12-25 and the checks on
a Mac from 2026-12-24. `comparator/manifest.sha256.gz` lists the SHA-256 of every
compiled file of the certifying run outside Mathlib. The Mac build reused
every module that the four new Stacks overrides do not affect, so its compile
times are short. The build of all modules, about 12 hours, is in commit `40f497c`.
The exported proof stays in `verification/runs/`. Its hash is in the table.

## Tests

```sh
python3 -B verification/test_verify.py
```

They run the tool on a tiny Lean project and confirm that a `sorry`, a changed
statement, a missing theorem and a compile error are all rejected. They also
cover stopping, resuming and the limits on macOS.
