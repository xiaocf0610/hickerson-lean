import Hickerson.WeightsUpper

/-!
## Integer tests and their soundness

The scale for the lower bound on log(a!) is 256000 / log 2. Taking
the binary logarithm of a^256 keeps the rounding error small.
-/

namespace Hickerson.Weights
open Real
noncomputable section

private theorem low_eq (a : ℕ) : low a = a * (1000 * (a^256).log2 - 369408) :=
  congrArg (fun k => a * (1000 * k - 369408)) (ilog_eq (a^256))

private theorem lower {m a : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) :
    low a * log 2 ≤ 256000 * L m := by
  have h := (log_bounds (show 0 < a^256 by positivity)).1
  rw [Nat.cast_pow, log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have ht : (369408 : ℝ) * log 2 ≥ 256000 := by linarith only [log_two_gt_d9]
  have ha' := Nat.cast_nonneg (α := ℝ) a
  rw [low_eq a]
  by_cases he : 369408 ≤ 1000 * (a^256).log2
  · rw [Nat.cast_mul, Nat.cast_sub he, Nat.cast_mul]
    norm_num only [Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left h ha', mul_le_mul_of_nonneg_left ht ha',
      (fac_est ha).1, L_mono ham]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge he), Nat.mul_zero, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by norm_num) (log_nonneg (by exact_mod_cast m.factorial_pos))

private theorem lowerMax {m a : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) :
    (max (66437 * 256000) (low a) : ℕ) * log 2 ≤
      256000 * max (66437 * log 2) (L m) := by
  rcases le_total (66437 * 256000) (low a) with h|h
  · rw [max_eq_right h]
    exact (lower ha ham).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  · rw [max_eq_left h]
    push_cast
    linarith only [le_max_left (66437 * log 2) (L m)]

theorem small_of_test {m a b : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) (hmb : m ≤ b)
    (ht : testSmall a b = true) :
    F m < 4340 ∧ F m + 6 < 0.069 * max (66437 * log 2) (L m) := by
  obtain ⟨hc,hd⟩ := of_decide_eq_true ht
  have hc' : 694 * (U a b : ℝ) < 4340000000 := by exact_mod_cast hc
  have hd' : 256000 * (U a b + (9000 : ℝ)) <
      69 * ((max (66437 * 256000) (low a) : ℕ) : ℝ) := by exact_mod_cast hd
  have hu := upper ham hmb
  constructor
  · have hl : log 2 < 0.694 := by linarith only [log_two_lt_d9]
    linarith only [hu, hc', mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg (α := ℝ) (U a b))]
  · have hp : 0 < log 2 := by linarith only [log_two_gt_d9]
    linarith only [hu, lowerMax ha ham, mul_lt_mul_of_pos_right hd' hp, log_two_gt_d9]

theorem large_of_test {m a b : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) (hmb : m ≤ b)
    (ht : testLarge a b = true) : F m < 0.0676 * L m := by
  have hc : 5 * 256000 * (U a b : ℝ) < 338 * (low a : ℝ) := by
    exact_mod_cast of_decide_eq_true ht
  have hp : 0 < log 2 := by linarith only [log_two_gt_d9]
  linarith only [upper ham hmb, lower ha ham, mul_lt_mul_of_pos_right hc hp]

end
end Hickerson.Weights


