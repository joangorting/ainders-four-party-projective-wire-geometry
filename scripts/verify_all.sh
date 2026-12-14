#!/usr/bin/env bash
set -euo pipefail

# Unified Paper 3 portable verification script
# Usage:
#   OAI_HARNESS=/path/to/oai_v4341_harness bash scripts/verify_all.sh [--plane]

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
WITH_PLANE=0
for arg in "$@"; do
  case "$arg" in
    --plane) WITH_PLANE=1 ;;
    *) echo "Unknown option: $arg" >&2; exit 2 ;;
  esac
done

echo "=== [1/5] Comment-stripped forbidden-token scan across lean/ ==="
python3 - "$ROOT/lean" <<'PY'
import re, sys
from pathlib import Path

root = Path(sys.argv[1])
pat = re.compile(r"\b(sorry|admit|axiom|implemented_by|extern|native_decide|unsafe)\b")

def strip_lean_comments(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i+2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i+2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            elif src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

bad = []
files = sorted(root.glob("*.lean"))
if len(files) < 45:
    print(f"ERROR: expected >= 45 Lean files, found {len(files)}", file=sys.stderr)
    sys.exit(1)
for p in files:
    clean = strip_lean_comments(p.read_text(encoding="utf-8"))
    for lineno, line in enumerate(clean.splitlines(), 1):
        m = pat.search(line)
        if m:
            bad.append(f"{p.name}:{lineno}: {m.group(0)}: {line.strip()}")
if bad:
    print("\n".join(bad), file=sys.stderr)
    sys.exit(1)
print(f"OK: Zero forbidden tokens across {len(files)} Lean files.")
PY

echo "=== [2/5] Zero-dependency Python verification suites (-O -E -B) ==="
(
  cd "$ROOT/python"
  python3 -O -E -B verify_matching_rates.py
  python3 -O -E -B verify_six_wire.py
  python3 -O -E -B verify_finite_controls.py
)

echo "=== [3/5] Checking Lean v4.34.1 toolchain & pinned OAI / Mathlib commits ==="
HARNESS="${OAI_HARNESS:-$HOME/openai-math-lab/oai_v4341/plane_harness}"
if [ ! -d "$HARNESS" ]; then
  echo "ERROR: OAI_HARNESS directory not found: $HARNESS" >&2
  exit 1
fi
LEAN_VER="$(cd "$HARNESS" && lake env lean --version)"
echo "  Lean: $LEAN_VER"
if ! echo "$LEAN_VER" | grep -q "4.34.1"; then
  echo "ERROR: Expected Lean 4.34.1, got: $LEAN_VER" >&2
  exit 1
fi
OAI_HEAD="$(git -C "$HARNESS/OAI" rev-parse HEAD 2>/dev/null || true)"
MATHLIB_HEAD="$(git -C "$HARNESS/.lake/packages/mathlib" rev-parse HEAD 2>/dev/null || true)"
if [ "$OAI_HEAD" != "0a7d702ba75db81ba09de7600adeefcd637588c1" ]; then
  echo "ERROR: Unexpected OAI HEAD: $OAI_HEAD" >&2
  exit 1
fi
if [ "$MATHLIB_HEAD" != "d13f23b723b8a846827a245b89c10fc7d3f11612" ]; then
  echo "ERROR: Unexpected Mathlib HEAD: $MATHLIB_HEAD" >&2
  exit 1
fi

echo "=== [4/5] Lean v4.34.1 45-module collision-free build (-DwarningAsError=true) ==="
BUILD_TMP="$(mktemp -d)"
trap 'rm -rf "$BUILD_TMP"' EXIT

if [ ! -f "$HARNESS/.lake/build/lib/lean/OAI/Computability/VPVNP/FlatteningWires.olean" ]; then
  echo "  building OAI.Computability.VPVNP.FlatteningWires in harness..."
  (cd "$HARNESS" && lake build OAI.Computability.VPVNP.FlatteningWires)
fi
LP="$(cd "$HARNESS" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$BUILD_TMP:$LP"

MODS=(
  CrownJewel1 CrownJewel1OAIBridge Rate CJ1Rate Sharp Bridge Discrete SiteBridge
  MatchTarget Rays Flags Envelope Check Universal BalancedTarget BalancedCheck Paper3NonAttainment
  Target Angles Flatten Plane Split Wire LimitTarget Graphs Limit Octic KiteTarget Kite
  Goal Strong Average Cover Moves Simple Columns Transfer Balanced Weight Boundary Obstruction Amplify Select Interpolate Discharge
)

AXIOM_LOG="$BUILD_TMP/axioms.log"
: > "$AXIOM_LOG"
for m in "${MODS[@]}"; do
  echo "  lean $m.lean"
  (cd "$HARNESS" && lake env lean -DwarningAsError=true -R "$ROOT/lean" -o "$BUILD_TMP/$m.olean" "$ROOT/lean/$m.lean") >> "$AXIOM_LOG"
done

EXPECTED_MIN=220
if [ "$WITH_PLANE" -eq 1 ]; then
  if [ ! -f "$ROOT/lean/UnconditionalClose.lean" ]; then
    echo "ERROR: --plane requested but lean/UnconditionalClose.lean is missing!" >&2
    exit 1
  fi
  echo "  lean UnconditionalClose.lean (--plane unconditional discharge)"
  (cd "$HARNESS" && lake env lean -DwarningAsError=true -R "$ROOT/lean" -o "$BUILD_TMP/UnconditionalClose.olean" "$ROOT/lean/UnconditionalClose.lean") >> "$AXIOM_LOG"
  EXPECTED_MIN=227
fi

echo "=== [5/5] Exact axiom count & cleanliness audit ==="
python3 - "$AXIOM_LOG" "$EXPECTED_MIN" <<'PY'
import re, sys
from pathlib import Path
text = Path(sys.argv[1]).read_text(encoding="utf-8")
expected_min = int(sys.argv[2])
normalized = re.sub(r"\n\s+", " ", text)
lines = [l.strip() for l in normalized.splitlines() if "depends on axioms:" in l]
if len(lines) < expected_min:
    print(f"ERROR: expected >= {expected_min} axiom receipts, found {len(lines)}", file=sys.stderr)
    sys.exit(1)
allowed = {"propext", "Classical.choice", "Quot.sound"}
for l in lines:
    m = re.match(r"^'[^']+' depends on axioms: \[([^\]]*)\]$", l)
    if not m:
        print(f"UNEXPECTED AXIOM LINE: {l}", file=sys.stderr)
        sys.exit(1)
    axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
    if not axs.issubset(allowed):
        print(f"NON-STANDARD AXIOM: {l}", file=sys.stderr)
        sys.exit(1)
print(f"OK: {len(lines)} axiom receipts verified (expected >= {expected_min}); all exclusively in {sorted(allowed)}.")
PY

if [ -n "${SAVE_AXIOM_LOG:-}" ]; then
  cp "$AXIOM_LOG" "$SAVE_AXIOM_LOG"
fi
echo "=== ALL CHECKS PASSED ==="
