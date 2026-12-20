module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Order.Lattice.Nat

/-!
# Challenge: Erdős Problem #647 — the divisor barrier and two endpoint intervals

[Erdős Problem #647](https://www.erdosproblems.com/647) asks whether there is an integer `n > 24`
with `max_{m < n} (m + τ m) ≤ n + 2`, where `τ m = σ 0 m` counts the positive divisors of `m`.
The problem is open and is **not** claimed here. In
[`FormalConjectures/ErdosProblems/647.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/647.lean)
of google-deepmind/formal-conjectures it is stated as

    theorem erdos_647 : ∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2

which is the left-hand side of `Barrier.transfer` below, word for word.

This file states four results of the repository; each is left as a `sorry` here and proved in
`Solution.lean`. The two definitions `Barrier.Good` and `Barrier.Covered` are copied word for
word from `Barrier.lean`, so that this file depends on Mathlib only (the same three imports as
`Barrier.lean`).

| Declaration | Meaning |
|---|---|
| `Barrier.wheel` | every `n > 100000` with `Good n` is divisible by `360360` |
| `Barrier.transfer` | under `Covered (10^23) hi`, the upstream existential is equivalent to a disjunction of two residual existentials |
| `Barrier.leftEnd` | no `n` in `(10^23, 10^23 + 10^9]` is `Good` |
| `Barrier.rightEnd` | no `n` in `(1.04 × 10^23 - 10^9, 1.04 × 10^23]` is `Good` |

The full exclusion of `(10^23, 1.04 × 10^23]` is done outside Lean by two C++20 programs and is
not a theorem of this file; `Barrier.transfer` keeps that coverage as an explicit hypothesis.
-/

@[expose] public section

namespace Barrier

open ArithmeticFunction.sigma

/-- `Good n`: `max_{m < n} (m + τ m) ≤ n + 2`, the inequality of Erdős Problem #647.
Verbatim from `Barrier.lean`. -/
def Good (n : ℕ) : Prop := (⨆ m : Fin n, m + σ 0 m) ≤ n + 2

/-- `Covered lo hi`: every multiple of `360360` in `(lo, hi]` carries an explicit divisor
certificate `(k, d)` with `d ∣ n - k`, `d^2 < n - k` and `2τ(d) ≥ k + 3`.
Verbatim from `Barrier.lean`. -/
def Covered (lo hi : ℕ) : Prop :=
  ∀ n : ℕ, lo < n → n ≤ hi → 360360 ∣ n →
    ∃ k d : ℕ, 0 < k ∧ d ∣ n-k ∧ d*d < n-k ∧ k+3 ≤ 2 * d.divisors.card

/-- Every `n > 100000` satisfying `Good n` is divisible by
`360360 = 2^3 · 3^2 · 5 · 7 · 11 · 13`. -/
theorem wheel {n : ℕ} (hn : 100000 < n) (h : Good n) : 360360 ∣ n := by
  sorry

/-- Exact transfer equivalence. Its left-hand side is `Erdos647.erdos_647` verbatim. Given
`Covered (10^23) hi` and `10^23 ≤ hi`, the upstream existential is equivalent to: some `Good n`
with `24 < n ≤ 10^23`, or some `Good n` with `n > hi`. -/
theorem transfer {hi : ℕ} (hc : Covered (10^23) hi) (hh : 10^23 ≤ hi) :
    (∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2) ↔
      (∃ n > 24, n ≤ 10^23 ∧ Good n) ∨ ∃ n > hi, Good n := by
  sorry

/-- No `n` in `(10^23, 10^23 + 10^9]` is `Good`. -/
theorem leftEnd : ∀ n : ℕ, 100000000000000000000000 < n → n ≤ 100000000000001000000000 → ¬Good n := by
  sorry

/-- No `n` in `(1.04 × 10^23 - 10^9, 1.04 × 10^23]` is `Good`. -/
theorem rightEnd : ∀ n : ℕ, 103999999999999000000000 < n → n ≤ 104000000000000000000000 → ¬Good n := by
  sorry

end Barrier

end
