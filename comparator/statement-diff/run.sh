#!/usr/bin/env bash
# Compare the resolution statement across the two Lean/Mathlib versions.
#
#   ./run.sh [WORKDIR]        default WORKDIR: ./work (ignored by git)
#
# What it does, in both environments (`old/`: Lean 4.33.1 with the Mathlib
# the resolution library uses; `new/`: Lean 4.37.0-rc1 with this
# repository's Mathlib):
#   1. fetch the prebuilt Mathlib for that environment,
#   2. compile the one statement file, `../resolution/Challenge.lean`,
#   3. export the statement and everything it depends on as kernel terms.
# Then it diffs the two exports with closure_diff.py.
#
# It also runs two comparisons inside the new environment alone:
#   - control: the statement as restated in CanonicalRingChallenge.lean,
#   - wiring: the unconditional challenge against a stand-in solution file
#     that imports all of Mathlib (new/WiringProbe.lean).
#
# Cost: two Mathlib clones, two prebuilt-Mathlib downloads (about 0.5 GB
# each, 7.5 GB unpacked each, 15 GB of disk in all), two small tools built
# from source (the exporter for Lean 4.33.1 and Mathlib's cache fetcher) and
# the compilation of five small files. No library is built: if the prebuilt
# Mathlib is not complete the script stops, it does not compile Mathlib from
# source.
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="$(cd "$HERE/../.." && pwd)"
WORK="${1:-$HERE/work}"
ROOT="Desingularization.LogResolutionFFiniteField"
ROOT_CRC="CanonicalResolution.LogResolutionFFiniteField"

mkdir -p "$WORK/old" "$WORK/new" "$WORK/out" "$WORK/tools"
WORK="$(cd "$WORK" && pwd)"

# The exporter has to be built with the compiler whose .olean files it reads.
# Lean 4.37 ships one (`leanexport`); for Lean 4.33.1 build lean4export.
OLD_TOOLCHAIN="$(cat "$HERE/old/lean-toolchain")"
LEAN4EXPORT_REV="15f6055e299ad5b89345e533cc2192f4cc00f659"
X_OLD="$WORK/tools/lean4export/.lake/build/bin/lean4export"
if [ ! -x "$X_OLD" ]; then
  mkdir -p "$WORK/tools/lean4export"
  git -C "$WORK/tools/lean4export" init -q
  git -C "$WORK/tools/lean4export" fetch -q --depth 1 https://github.com/leanprover/lean4export.git "$LEAN4EXPORT_REV"
  git -C "$WORK/tools/lean4export" checkout -q FETCH_HEAD
  (cd "$WORK/tools/lean4export" && lake "+$OLD_TOOLCHAIN" build)
fi

# Stage the two environments. The statement file is the same in both.
cp "$HERE/old/lean-toolchain" "$HERE/old/lakefile.toml" "$HERE/old/lake-manifest.json" "$WORK/old/"
cp "$HERE/new/lean-toolchain" "$HERE/new/lakefile.toml" "$HERE/new/lake-manifest.json" "$WORK/new/"
cp "$REPO/comparator/resolution/Challenge.lean" "$WORK/old/Challenge.lean"
cp "$REPO/comparator/resolution/Challenge.lean" "$WORK/new/Challenge.lean"
cp "$REPO/CanonicalRingChallenge.lean" "$WORK/new/CanonicalRingChallenge.lean"
cp "$REPO/CanonicalRingUnconditional.lean" "$WORK/new/CanonicalRingUnconditional.lean"
cp "$HERE/new/WiringProbe.lean" "$WORK/new/WiringProbe.lean"

echo "== old environment ($OLD_TOOLCHAIN)"
(
  cd "$WORK/old"
  lake exe cache get
  lake build --no-build Mathlib   # stop here if Mathlib would be compiled
  lake build Challenge
  lake env "$X_OLD" Challenge -- "$ROOT" > "$WORK/out/old.ndjson"
)

echo "== new environment ($(cat "$HERE/new/lean-toolchain"))"
(
  cd "$WORK/new"
  lake exe cache get
  lake build --no-build Mathlib   # stop here if Mathlib would be compiled
  lake build Challenge CanonicalRingChallenge CanonicalRingUnconditional WiringProbe
  lake env leanexport Challenge -- "$ROOT" > "$WORK/out/new.ndjson"
  lake env leanexport CanonicalRingChallenge -- "$ROOT_CRC" > "$WORK/out/new-crc.ndjson"
  lake env leanexport CanonicalRingUnconditional -- CanonicalRingUnconditional > "$WORK/out/wiring-challenge.ndjson"
  lake env leanexport WiringProbe -- WiringRestated WiringTypeOf > "$WORK/out/wiring-probe.ndjson"
)

echo "== control: the same statement typed twice in the new environment"
python3 -I "$HERE/closure_diff.py" diff "$WORK/out/new.ndjson" "$WORK/out/new-crc.ndjson" \
  --root-old "$ROOT" --root-new "$ROOT_CRC" --json "$WORK/out/control.json" | tee "$WORK/out/control.txt"

echo "== measurement: old environment against new environment"
python3 -I "$HERE/closure_diff.py" diff "$WORK/out/old.ndjson" "$WORK/out/new.ndjson" \
  --root-old "$ROOT" --root-new "$ROOT" --json "$WORK/out/old-new.json" | tee "$WORK/out/old-new.txt"

for W in WiringRestated WiringTypeOf; do
  echo "== wiring: the unconditional challenge against $W"
  python3 -I "$HERE/closure_diff.py" diff "$WORK/out/wiring-challenge.ndjson" "$WORK/out/wiring-probe.ndjson" \
    --root-old CanonicalRingUnconditional --root-new "$W" --json "$WORK/out/wiring-$W.json" | tee "$WORK/out/wiring-$W.txt"
done

echo "results in $WORK/out"
