module

public import Hickerson.WeightsFloor

@[expose] public section

/-! ## The analytic tail, valid from 40000 onwards -/

namespace Hickerson.Weights
open Real

private theorem log_le_bits {a b : ℕ} (ha : 0 < a) (h : a ^ 1000 ≤ 2 ^ b) :
    1000 * log a ≤ b * log (2 : ℝ) := by
  have h' := log_le_log (by positivity : (0 : ℝ) < (a : ℝ)^1000)
    (show (a : ℝ)^1000 ≤ 2^b by exact_mod_cast h)
  rw [log_pow, log_pow] at h'
  exact_mod_cast h'

private theorem bits_le_log {a b : ℕ} (h : 2 ^ b ≤ a ^ 1000) :
    b * log (2 : ℝ) ≤ 1000 * log a := by
  have h' := log_le_log (by positivity : (0 : ℝ) < (2 : ℝ)^b)
    (show (2 : ℝ)^b ≤ a^1000 by exact_mod_cast h)
  rw [log_pow, log_pow] at h'
  exact_mod_cast h'

private theorem log_bounds_large {m : ℕ} (hm : 40000 ≤ m) :
    10.55 ≤ log m ∧ 3000 * log m ≤ m := by
  have hm' : (40000 : ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (0 : ℝ) < m := by linarith
  have he : log (32768 : ℝ) = 15 * log 2 := by
    rw [show (32768 : ℝ) = 2^15 by norm_num, log_pow]; norm_num
  have ht := log_le_sub_one_of_pos (div_pos hmp (by norm_num : (0 : ℝ) < 32768))
  rw [log_div hmp.ne' (by norm_num), he] at ht
  have h := log_le_log (by positivity : (0 : ℝ) < 2^1523)
    (show (2 : ℝ)^1523 ≤ (m : ℝ)^100 by
      exact_mod_cast (show 2^1523 ≤ 40000^100 by decide +kernel).trans (Nat.pow_le_pow_left hm _))
  rw [log_pow, log_pow] at h
  norm_num at h
  constructor
  · linarith only [h, log_two_gt_d9]
  · linarith only [ht, hm', log_two_lt_d9]

private theorem logs :
    log 3 ≤ 1.1 ∧ 1.386 ≤ log 4 ∧ log 5 ≤ 1.61 ∧ 1.79 ≤ log 6 ∧ log 7 ≤ 1.947 := by
  have h3 := log_le_bits (a := 3) (b := 1585) (by decide) (by decide +kernel)
  have h4 := bits_le_log (a := 4) (b := 2000) (by decide +kernel)
  have h5 := log_le_bits (a := 5) (b := 2322) (by decide) (by decide +kernel)
  have h6 := bits_le_log (a := 6) (b := 2584) (by decide +kernel)
  have h7 := log_le_bits (a := 7) (b := 2808) (by decide) (by decide +kernel)
  norm_num at h3 h4 h5 h6 h7
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h3, log_two_lt_d9]
  · linarith only [h4, log_two_gt_d9]
  · linarith only [h5, log_two_lt_d9]
  · linarith only [h6, log_two_gt_d9]
  · linarith only [h7, log_two_lt_d9]

set_option maxHeartbeats 900000 in
theorem tail {m : ℕ} (hm : 40000 ≤ m) : F m < 0.0676 * L m := by
  have hm' : (40000 : ℝ) ≤ m := by exact_mod_cast hm
  have h₀ := Nat.cast_nonneg (α := ℝ) m
  obtain ⟨hl,hu⟩ := log_bounds_large hm
  obtain ⟨h3,h4,h5,h6,h7⟩ := logs
  have h2 : log 2 ≤ 0.694 := by linarith only [log_two_lt_d9]
  have ha := (L_div (d := 2) (m := m) (by decide) (by omega)).1
  have hb := (L_div (d := 3) (m := m) (by decide) (by omega)).1
  have hc := (L_div (d := 4) (m := m) (by decide) (by omega)).2
  have hd := (L_div (d := 5) (m := m) (by decide) (by omega)).1
  have he := (L_div (d := 6) (m := m) (by decide) (by omega)).2
  have hf := (L_div (d := 7) (m := m) (by decide) (by omega)).1
  norm_num only [Nat.cast_ofNat] at ha hb hc hd he hf
  linarith only [factorial_majorant m, (fac_est (n := m) (by omega)).2,
    ha,hb,hc,hd,he,hf,hm',hu,mul_le_mul_of_nonneg_left hl h₀,
    mul_le_mul_of_nonneg_left h2 h₀, mul_le_mul_of_nonneg_left h3 h₀,
    mul_le_mul_of_nonneg_left h4 h₀, mul_le_mul_of_nonneg_left h5 h₀,
    mul_le_mul_of_nonneg_left h6 h₀, mul_le_mul_of_nonneg_left h7 h₀]

end Hickerson.Weights
