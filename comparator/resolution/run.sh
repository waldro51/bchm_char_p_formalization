#!/usr/bin/env bash
# Run the comparator on the resolution challenge.
#
#   ./run.sh                             slim solution        (comparator.json)
#   ./run.sh comparator-upstream.json    upstream Main.lean   (whole library)
#   ./run.sh comparator-control.json     negative control, must be REJECTED
#
# A real run needs Linux with `landrun` on PATH. Without a sandbox the verdict
# is not trustworthy, because building the solution runs untrusted code. For a
# dry run of the harness only (for example the negative control on macOS) pass
#   ./run.sh comparator-control.json --no-sandbox
set -euo pipefail
cd "$(dirname "$0")"

CONFIG="comparator.json"
NO_SANDBOX=0
for arg in "$@"; do
  case "$arg" in
    --no-sandbox) NO_SANDBOX=1 ;;
    *.json) CONFIG="$arg" ;;
    *) echo "unknown argument: $arg" >&2; exit 2 ;;
  esac
done
[ -f "$CONFIG" ] || { echo "no such config: $CONFIG" >&2; exit 2; }

TOOLCHAIN="$(cat lean-toolchain)"
# leanprover/comparator, tag v4.33.0. Lean 4.33.1 predates `lake comparator`
# (in core from v4.35.0), so the standalone tool is used, built with the same
# toolchain as the project because it reads the project's .olean files.
COMPARATOR_REV="3927ad383f208ae977c340a91c48ac9b497d2097"
TOOLS="${TOOLS_DIR:-$PWD/.tools}"
CMP="$TOOLS/comparator"

# 1. Build the comparator and lean4export once.
if [ ! -x "$CMP/.lake/build/bin/comparator" ]; then
  mkdir -p "$CMP"
  git -C "$CMP" init -q
  git -C "$CMP" fetch -q --depth 1 https://github.com/leanprover/comparator.git "$COMPARATOR_REV"
  git -C "$CMP" checkout -q FETCH_HEAD
  (cd "$CMP" && lake "+$TOOLCHAIN" build lean4export comparator)
fi
export COMPARATOR_LEAN4EXPORT="$CMP/.lake/packages/lean4export/.lake/build/bin/lean4export"

# 2. Pick the sandbox.
REAL_SANDBOX=1
if [ -n "${COMPARATOR_LANDRUN:-}" ]; then
  :
elif [ "$NO_SANDBOX" = 1 ]; then
  COMPARATOR_LANDRUN="$CMP/scripts/fake-landrun.sh"
  REAL_SANDBOX=0
  echo "WARNING: --no-sandbox. Untrusted code runs unconfined and the verdict below" >&2
  echo "WARNING: only shows that the harness works. It certifies nothing." >&2
elif command -v landrun >/dev/null 2>&1; then
  COMPARATOR_LANDRUN="$(command -v landrun)"
else
  echo "landrun not found. A real run needs Linux with landrun installed." >&2
  echo "For a dry run of the harness, add --no-sandbox." >&2
  exit 2
fi
export COMPARATOR_LANDRUN

# 3. Fetch the pinned dependencies and the prebuilt Mathlib. This clones the
#    resolution library but does not build it: the comparator builds the
#    solution itself, inside the sandbox.
lake exe cache get

# 4. The challenge must be exactly what the pinned upstream file generates.
python3 -I scripts/extract_challenge.py \
  .lake/packages/Desingularization/Desingularization/Statements.lean --check Challenge.lean

# 5. Run.
mkdir -p logs
LOG="logs/$(basename "$CONFIG" .json)-$(date -u +%Y%m%dT%H%M%SZ).log"
CMD=(lake env "$CMP/.lake/build/bin/comparator" "$CONFIG")
if [ "$REAL_SANDBOX" = 1 ] && command -v systemd-run >/dev/null 2>&1; then
  # landrun cannot block UNIX sockets; the comparator README asks for this wrapper.
  CMD=(systemd-run --property=RestrictAddressFamilies=~AF_UNIX --user --pty
       -E "PATH=$PATH" -E "COMPARATOR_LANDRUN=$COMPARATOR_LANDRUN"
       -E "COMPARATOR_LEAN4EXPORT=$COMPARATOR_LEAN4EXPORT"
       --working-directory "$PWD" -- "${CMD[@]}")
fi
echo "config: $CONFIG   log: $LOG"
set +e
"${CMD[@]}" 2>&1 | tee "$LOG"
STATUS="${PIPESTATUS[0]}"
set -e

# 6. Verdict.
if [ "$CONFIG" = "comparator-control.json" ]; then
  if [ "$STATUS" != 0 ] && grep -q "Illegal axiom detected: 'sorryAx'" "$LOG"; then
    echo "CONTROL OK: statements matched and the sorry proof was rejected."
    exit 0
  fi
  echo "CONTROL FAILED: expected a rejection for sorryAx. See $LOG" >&2
  exit 1
fi
if [ "$STATUS" = 0 ] && grep -q "Your solution is okay!" "$LOG"; then
  [ "$REAL_SANDBOX" = 1 ] && echo "ACCEPTED." || echo "ACCEPTED, but without a sandbox: not a certificate."
  exit 0
fi
echo "REJECTED or failed (exit $STATUS). See $LOG" >&2
exit 1
