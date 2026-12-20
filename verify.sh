#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export PYTHONDONTWRITEBYTECODE=1

FULL_REPLAY=0
for arg in "$@"; do
  case "$arg" in
    --full-replay) FULL_REPLAY=1 ;;
    *)
      echo "Unknown argument: $arg" >&2
      echo "Usage: bash verify.sh [--full-replay]" >&2
      exit 2
      ;;
  esac
done

echo "== checking SHA256SUMS"
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c SHA256SUMS
else
  shasum -a 256 -c SHA256SUMS
fi

echo "== checking upstream statement match against pinned upstream/647.lean.txt"
python3 -B - <<'PY'
from pathlib import Path
upstream = Path("upstream/647.lean.txt").read_text()
stmt = "∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2"
assert f"theorem erdos_647 : {stmt} := by" in upstream, "missing upstream theorem erdos_647"
for name in ("Barrier.lean", "Challenge.lean", "Solution.lean"):
    assert f"({stmt}) ↔" in Path(name).read_text(), f"{name}: Barrier.transfer LHS does not match upstream erdos_647"
print("PASS: Barrier.transfer LHS matches upstream/647.lean.txt verbatim (Barrier.lean, Challenge.lean, Solution.lean)")
PY

echo "== checking that Challenge.lean states and Solution.lean proves the same four theorems"
python3 -B - <<'PY'
import re
from pathlib import Path
def norm(s):
    return re.sub(r"\s+", " ", s).strip()
challenge = {m.group(1): norm(m.group(2)) for m in
             re.finditer(r"(?m)^theorem (\w+) (.*?):= by\n  sorry$", Path("Challenge.lean").read_text(), re.S)}
solution = {m.group(1): norm(m.group(2)) for m in
            re.finditer(r"(?m)^theorem (\w+) (.*?) :=", Path("Solution.lean").read_text(), re.S)}
expected = ["leftEnd", "rightEnd", "transfer", "wheel"]
assert sorted(challenge) == expected, f"Challenge.lean states {sorted(challenge)}"
assert sorted(solution) == expected, f"Solution.lean proves {sorted(solution)}"
for name in expected:
    assert challenge[name] == solution[name], (name, challenge[name], solution[name])
print("PASS: the four statements are identical in Challenge.lean and Solution.lean")
PY

tmpdir="$(mktemp -d)"
trap 'rm -rf "$tmpdir"' EXIT

echo "== verifying deterministic regeneration of Ends.lean from gen_ends.py"
python3 -B gen_ends.py > "$tmpdir/Ends.lean"
cmp -s "$tmpdir/Ends.lean" Ends.lean
echo "PASS: gen_ends.py reproduces Ends.lean byte-for-byte"

echo "== compiling C++20 verifier (check.cpp) and independent producer (search.cpp)"
CXX_FLAGS=(-std=c++20 -O3)
if [ "$FULL_REPLAY" -eq 1 ] && [ "$(uname -m)" = "x86_64" ]; then
  CXX_FLAGS+=(-march=native -mprefer-vector-width=512)
fi
g++ "${CXX_FLAGS[@]}" check.cpp -o "$tmpdir/check"
g++ "${CXX_FLAGS[@]}" search.cpp -o "$tmpdir/search"

echo "== running C++ self-test"
"$tmpdir/check" --self-test

echo "== running Python small checks and malformed-certificate rejection tests (tests.py)"
python3 -B tests.py "$tmpdir/check"

if [ "$FULL_REPLAY" -eq 1 ]; then
  echo "== running full deterministic C++20 replay on certificate.txt"
  "$tmpdir/check" certificate.txt
fi

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== fetching Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

echo "== elaborating Challenge.lean (exactly four deliberate sorry warnings, nothing else)"
rc=0
lake env lean Challenge.lean > "$tmpdir/challenge.log" 2>&1 || rc=$?
cat "$tmpdir/challenge.log"
[ "$rc" -eq 0 ] || { echo "FAIL: Challenge.lean did not elaborate (exit $rc)"; exit 1; }
n_sorry="$(grep -cE "declaration uses .sorry." "$tmpdir/challenge.log" || true)"
[ "$n_sorry" -eq 4 ] || { echo "FAIL: expected 4 sorry warnings in Challenge.lean, found $n_sorry"; exit 1; }
if grep -E "error|warning" "$tmpdir/challenge.log" | grep -Ev "declaration uses .sorry." | grep -q .; then
  echo "FAIL: unexpected diagnostics in Challenge.lean"
  exit 1
fi
echo "PASS: Challenge.lean elaborates with exactly the four statement holes"

echo "== running Lean 4 gate (build, leanchecker kernel replay, 14-theorem axiom audit)"
python3 -B audit/lean_gate.py \
  --root "$PWD" \
  --module Barrier \
  --module Ends \
  --module Solution \
  --theorem Barrier.shifts \
  --theorem Barrier.lower \
  --theorem Barrier.reject \
  --theorem Barrier.boundary \
  --theorem Barrier.next \
  --theorem Barrier.wheel_thm \
  --theorem Barrier.interval \
  --theorem Barrier.transfer_thm \
  --theorem Barrier.leftEnd_thm \
  --theorem Barrier.rightEnd_thm \
  --theorem Barrier.wheel \
  --theorem Barrier.transfer \
  --theorem Barrier.leftEnd \
  --theorem Barrier.rightEnd
