module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Order.Lattice.Nat

/-!
# The divisor barrier for Erdős Problem #647

`Good n` restates the inequality of [Erdős Problem #647](https://www.erdosproblems.com/647):
`max_{m < n} (m + τ m) ≤ n + 2`, written with `ArithmeticFunction.sigma` as in
`FormalConjectures/ErdosProblems/647.lean` of google-deepmind/formal-conjectures. The theorems
here are proved without `sorry`; the four headline statements `Barrier.wheel`, `Barrier.transfer`,
`Barrier.leftEnd` and `Barrier.rightEnd` are restated in `Challenge.lean` and proved in
`Solution.lean` from `wheel_thm`, `transfer_thm` (`Barrier.lean`), `leftEnd_thm` and
`rightEnd_thm` (`Ends.lean`).

Everything in this module is public except the `step*` lemmas, which only `wheel_thm` uses.
-/

@[expose] public section

namespace Barrier
open ArithmeticFunction.sigma

def Good (n : ℕ) : Prop := (⨆ m : Fin n, m + σ 0 m) ≤ n + 2

theorem shifts {n : ℕ} (hn : 0 < n) :
    Good n ↔ ∀ k : ℕ, 1 ≤ k → k < n → σ 0 (n-k) ≤ k+2 := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · intro h k hk hl
    have H := (le_ciSup (f := fun m : Fin n => (m : ℕ) + σ 0 m)
      (Set.finite_range _).bddAbove ⟨n-k, by omega⟩).trans h
    change n-k + σ 0 (n-k) ≤ n+2 at H
    omega
  · intro h
    apply ciSup_le
    intro m
    change m.val + σ 0 m.val ≤ n+2
    by_cases hz : m.val = 0
    · simp [hz]
    have H := h (n-m.val) (by omega) (by omega)
    rw [Nat.sub_sub_self m.isLt.le] at H
    omega

theorem lower {d m : ℕ} (hd : d ∣ m) (hs : d*d < m) :
    2 * d.divisors.card ≤ σ 0 m := by
  rw [ArithmeticFunction.sigma_zero_apply]
  obtain ⟨q, rfl⟩ := hd
  have hq : d < q := Nat.lt_of_mul_lt_mul_left hs
  have hn : d*q ≠ 0 := by omega
  have hp : 0 < q := by omega
  have inj : Function.Injective (fun a : ℕ => a*q) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_right hp he
  have sep : Disjoint d.divisors (d.divisors.image (fun a => a*q)) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hx))
      (Nat.dvd_of_mem_divisors hx)
    have h2 := Nat.le_mul_of_pos_left q (Nat.pos_of_mem_divisors ha)
    omega
  rw [two_mul]
  have sub : d.divisors ∪ d.divisors.image (fun a => a*q) ⊆ (d*q).divisors := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact Nat.divisors_subset_of_dvd hn (dvd_mul_right d q) h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors ha) q, hn⟩
  have ct := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint sep, Finset.card_image_of_injective _ inj] at ct
  exact ct

theorem reject {n k d : ℕ} (hk : 0 < k) (hd : d ∣ n-k) (hs : d*d < n-k)
    (ht : k+3 ≤ 2 * d.divisors.card) : ¬ Good n := by
  intro h
  have H := (shifts (n := n) (by omega)).mp h k hk (by omega)
  have := ht.trans (lower hd hs)
  omega

theorem boundary : Good 24 := by
  apply ciSup_le
  decide

theorem next : ¬Good 25 := reject (k := 1) (d := 2) (by decide)
  (by decide) (by decide) (by decide)

private theorem step2 {n : ℕ} (hn : 100000 < n) (h : Good n) (hw : 1 ∣ n) :
    2 ∣ n := by
  obtain ⟨q, rfl⟩ := hw
  have hr : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hr with hr|hr
  · omega
  · exact (reject (k := 1) (d := 2) (by decide) (by omega) (by omega) (by decide) h).elim

private theorem step4 {n : ℕ} (hn : 100000 < n) (h : Good n) (hw : 2 ∣ n) :
    4 ∣ n := by
  obtain ⟨q, rfl⟩ := hw
  have hr : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hr with hr|hr
  · omega
  · exact (reject (k := 2) (d := 4) (by decide) (by omega) (by omega) (by decide) h).elim

private theorem step8 {n : ℕ} (hn : 100000 < n) (h : Good n) (hw : 4 ∣ n) :
    8 ∣ n := by
  obtain ⟨q, rfl⟩ := hw
  have hr : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hr with hr|hr
  · omega
  · exact (reject (k := 4) (d := 8) (by decide) (by omega) (by omega) (by decide) h).elim

private theorem step24 {n : ℕ} (hn : 100000 < n) (h : Good n) (hw : 8 ∣ n) :
    24 ∣ n := by
  obtain ⟨q, rfl⟩ := hw
  have hr : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hr with hr|hr|hr
  · omega
  · exact (reject (k := 2) (d := 6) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 1) (d := 3) (by decide) (by omega) (by omega) (by decide) h).elim

private theorem step72 {n : ℕ} (hn : 100000 < n) (h : Good n) (hw : 24 ∣ n) :
    72 ∣ n := by
  obtain ⟨q, rfl⟩ := hw
  have hr : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hr with hr|hr|hr
  · omega
  · exact (reject (k := 6) (d := 18) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 3) (d := 9) (by decide) (by omega) (by omega) (by decide) h).elim

private theorem step360 {n : ℕ} (hn : 100000 < n) (h : Good n) (hw : 72 ∣ n) :
    360 ∣ n := by
  obtain ⟨q, rfl⟩ := hw
  have hr : q % 5 = 0 ∨ q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
  rcases hr with hr|hr|hr|hr|hr
  · omega
  · exact (reject (k := 2) (d := 10) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 4) (d := 20) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 1) (d := 5) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 3) (d := 15) (by decide) (by omega) (by omega) (by decide) h).elim

private theorem step2520 {n : ℕ} (hn : 100000 < n) (h : Good n) (hw : 360 ∣ n) :
    2520 ∣ n := by
  obtain ⟨q, rfl⟩ := hw
  have hr : q % 7 = 0 ∨ q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 3 ∨ q % 7 = 4 ∨ q % 7 = 5 ∨ q % 7 = 6 := by omega
  rcases hr with hr|hr|hr|hr|hr|hr|hr
  · omega
  · exact (reject (k := 3) (d := 21) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 6) (d := 42) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 2) (d := 14) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 5) (d := 35) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 1) (d := 7) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 4) (d := 28) (by decide) (by omega) (by omega) (by decide) h).elim

private theorem step27720 {n : ℕ} (hn : 100000 < n) (h : Good n) (hw : 2520 ∣ n) :
    27720 ∣ n := by
  obtain ⟨q, rfl⟩ := hw
  have hr : q % 11 = 0 ∨ q % 11 = 1 ∨ q % 11 = 2 ∨ q % 11 = 3 ∨ q % 11 = 4 ∨ q % 11 = 5 ∨ q % 11 = 6 ∨ q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 9 ∨ q % 11 = 10 := by omega
  rcases hr with hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr
  · omega
  · exact (reject (k := 1) (d := 11) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 2) (d := 22) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 3) (d := 33) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 4) (d := 44) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 5) (d := 55) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 6) (d := 66) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 18) (d := 198) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 8) (d := 88) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 9) (d := 99) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 10) (d := 110) (by decide) (by omega) (by omega) (by decide) h).elim

private theorem step360360 {n : ℕ} (hn : 100000 < n) (h : Good n) (hw : 27720 ∣ n) :
    360360 ∣ n := by
  obtain ⟨q, rfl⟩ := hw
  have hr : q % 13 = 0 ∨ q % 13 = 1 ∨ q % 13 = 2 ∨ q % 13 = 3 ∨ q % 13 = 4 ∨ q % 13 = 5 ∨ q % 13 = 6 ∨ q % 13 = 7 ∨ q % 13 = 8 ∨ q % 13 = 9 ∨ q % 13 = 10 ∨ q % 13 = 11 ∨ q % 13 = 12 := by omega
  rcases hr with hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr
  · omega
  · exact (reject (k := 4) (d := 52) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 8) (d := 104) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 12) (d := 156) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 3) (d := 39) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 20) (d := 260) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 24) (d := 312) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 2) (d := 26) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 6) (d := 78) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 10) (d := 130) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 1) (d := 13) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 5) (d := 65) (by decide) (by omega) (by omega) (by decide) h).elim
  · exact (reject (k := 9) (d := 117) (by decide) (by omega) (by omega) (by decide) h).elim

/-- `360360 ∣ n` for every `n > 100000` with `Good n`. This is the proof behind the public
`Barrier.wheel` of `Solution.lean`. -/
theorem wheel_thm {n : ℕ} (hn : 100000 < n) (h : Good n) : 360360 ∣ n :=
  step360360 hn h (step27720 hn h (step2520 hn h (step360 hn h (step72 hn h
    (step24 hn h (step8 hn h (step4 hn h (step2 hn h (one_dvd _)))))))))


def Covered (lo hi : ℕ) : Prop :=
  ∀ n : ℕ, lo < n → n ≤ hi → 360360 ∣ n →
    ∃ k d : ℕ, 0 < k ∧ d ∣ n-k ∧ d*d < n-k ∧ k+3 ≤ 2 * d.divisors.card

theorem interval {lo hi : ℕ} (hlo : 100000 ≤ lo) (hc : Covered lo hi) :
    ∀ n, lo < n → n ≤ hi → ¬Good n := by
  intro n hn ht h
  obtain ⟨k,d,hk,hd,hs,hc'⟩ := hc n hn ht (wheel_thm (by omega) h)
  exact reject hk hd hs hc' h

/-- This is the proof behind the public `Barrier.transfer` of `Solution.lean`. -/
theorem transfer_thm {hi : ℕ} (hc : Covered (10^23) hi) (hh : 10^23 ≤ hi) :
    (∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2) ↔
      (∃ n > 24, n ≤ 10^23 ∧ Good n) ∨ ∃ n > hi, Good n := by
  constructor
  · rintro ⟨n, hn, h⟩
    by_cases h₁ : n ≤ 10^23
    · exact Or.inl ⟨n, hn, h₁, h⟩
    by_cases h₂ : n ≤ hi
    · exact (interval (by decide) hc n (by omega) h₂ h).elim
    exact Or.inr ⟨n, by omega, h⟩
  · rintro (⟨n, hn, _, h⟩|⟨n, hn, h⟩)
    · exact ⟨n, hn, h⟩
    · exact ⟨n, by omega, h⟩

end Barrier

end
