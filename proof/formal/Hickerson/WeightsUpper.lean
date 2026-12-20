import Hickerson.WeightsSieve
import Mathlib.Tactic.IntervalCases

/-! ## Upper bounds with opposite endpoints for the two signs -/

namespace Hickerson.Weights
open Real Finset

private def takeTerm (k d : ℕ) (x : ℝ) := if d ≤ k then x else 0

set_option maxHeartbeats 600000 in
private theorem point (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    1000 * (E k * x) + 264 * takeTerm k 2 x + 72 * takeTerm k 3 x + 72 * takeTerm k 4 x +
    58 * takeTerm k 5 x + 40 * takeTerm k 6 x + 31 * takeTerm k 7 x +
    26 * takeTerm k 8 x + 19 * takeTerm k 9 x + 16 * takeTerm k 10 x ≤ 736 * x := by
  by_cases h : k < 10
  · interval_cases k <;> norm_num [E, cost, takeTerm] <;> linarith
  · have hc : cost k = 138 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ k by omega)
      rw [add_comm]
      rfl
    unfold E takeTerm
    simp only [hc, ite_eq_left (show 2 ≤ k by omega), ite_eq_left (show 3 ≤ k by omega),
      ite_eq_left (show 4 ≤ k by omega), ite_eq_left (show 5 ≤ k by omega), ite_eq_left (show 6 ≤ k by omega),
      ite_eq_left (show 7 ≤ k by omega), ite_eq_left (show 8 ≤ k by omega), ite_eq_left (show 9 ≤ k by omega),
      ite_eq_left (show 10 ≤ k by omega), Nat.cast_ofNat]
    linarith

private theorem cut_sum {d : ℕ} (m : ℕ) (hd : 0 < d) :
    S (m/d) = ∑ p ∈ range (m+1), takeTerm (m/p) d (log (sieve p : ℝ)) := by
  unfold S
  have ht (p : ℕ) (hp : p ≠ 0) : d ≤ m/p ↔ p ≤ m/d := by
    rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hp), Nat.le_div_iff_mul_le hd, mul_comm d]
  calc
    _ = ∑ p ∈ range (m/d+1), takeTerm (m/p) d (log (sieve p : ℝ)) := by
      apply sum_congr rfl
      intro p hp
      by_cases h : p = 0
      · simp [h, takeTerm, show sieve 0 = 0 by decide]
      · rw [takeTerm, ite_eq_left ((ht p h).mpr (Nat.le_of_lt_succ (mem_range.mp hp)))]
    _ = _ := by
      apply sum_subset (range_mono (Nat.succ_le_succ (Nat.div_le_self m d)))
      intro p _ hp
      have h : m/d < p := by simp at hp; omega
      rw [takeTerm, ite_eq_right (mt (ht p (Nat.ne_of_gt ((Nat.zero_le _).trans_lt h))).mp (Nat.not_le.mpr h))]

private theorem sieve_sum (m : ℕ) :
    F m ≤ ∑ p ∈ range (m+1), E (m/p) * log (sieve p : ℝ) := by
  calc
    F m = ∑ p ∈ (range (m+1)).filter Nat.Prime, E (m/p) * log (sieve p : ℝ) := by
      apply sum_congr rfl
      intro p hp
      rw [sieve_prime (mem_filter.mp hp).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
      mul_nonneg (by unfold E; positivity) (sieve_log_nonneg p)

private theorem sieve_bound (m : ℕ) :
    1000 * F m + 264 * S (m/2) + 72 * S (m/3) + 72 * S (m/4) +
      58 * S (m/5) + 40 * S (m/6) + 31 * S (m/7) + 26 * S (m/8) +
      19 * S (m/9) + 16 * S (m/10) ≤ 736 * S m := by
  have h := sum_le_sum (s := range (m+1)) fun p _ => point (m/p) _ (sieve_log_nonneg p)
  simp only [sum_add_distrib, ← Finset.mul_sum] at h
  rw [cut_sum m (by decide : 0 < 2), cut_sum m (by decide : 0 < 3),
    cut_sum m (by decide : 0 < 4), cut_sum m (by decide : 0 < 5),
    cut_sum m (by decide : 0 < 6), cut_sum m (by decide : 0 < 7),
    cut_sum m (by decide : 0 < 8), cut_sum m (by decide : 0 < 9), cut_sum m (by decide : 0 < 10)]
  unfold S
  linarith only [h, sieve_sum m]

private theorem S_mono : Monotone S := by
  intro a b h
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
    fun p _ _ => sieve_log_nonneg p

set_option maxHeartbeats 600000 in
theorem upper {a b m : ℕ} (ha : a ≤ m) (hb : m ≤ b) :
    1000 * F m ≤ U a b * log 2 := by
  have h₁ (j : ℕ) : bits (a/j) * log 2 ≤ S (m/j) :=
    (bits_bounds _).1.trans (S_mono (Nat.div_le_div_right ha))
  have h₂ := (S_mono hb).trans (bits_bounds b).2
  have h₃ : (736 : ℝ) * (bits b + 1 : ℝ) ≤ U a b + (debit a : ℝ) := by
    exact_mod_cast (show 736 * (bits b + 1) ≤ U a b + debit a by unfold U; omega)
  unfold debit at h₃
  push_cast at h₃
  linarith only [sieve_bound m, h₁ 2, h₁ 3, h₁ 4, h₁ 5, h₁ 6, h₁ 7, h₁ 8, h₁ 9, h₁ 10,
    h₂, mul_le_mul_of_nonneg_right h₃ (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

end Hickerson.Weights
