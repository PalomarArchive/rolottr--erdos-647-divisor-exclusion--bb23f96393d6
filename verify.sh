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
barrier = Path("Barrier.lean").read_text()
stmt = "∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2"
assert f"theorem erdos_647 : {stmt} := by" in upstream, "missing upstream theorem erdos_647"
assert f"({stmt}) ↔" in barrier, "Barrier.transfer LHS does not match upstream erdos_647"
print("PASS: Barrier.transfer LHS matches upstream/647.lean.txt verbatim")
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

echo "== running Lean 4 gate (build, leanchecker kernel replay, 10-theorem axiom audit)"
python3 -B audit/lean_gate.py \
  --root "$PWD" \
  --module Barrier \
  --module Ends \
  --theorem Barrier.shifts \
  --theorem Barrier.lower \
  --theorem Barrier.reject \
  --theorem Barrier.boundary \
  --theorem Barrier.next \
  --theorem Barrier.wheel \
  --theorem Barrier.interval \
  --theorem Barrier.transfer \
  --theorem Barrier.leftEnd \
  --theorem Barrier.rightEnd
