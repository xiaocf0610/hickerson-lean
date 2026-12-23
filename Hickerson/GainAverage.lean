module

public import Hickerson.GainLocal

@[expose] public section

/-!
Integer comparisons for the eight small multiplicities and the common
slope estimate for the infinite tail. The entries b_m are witnesses for a
lower bound. Their being the greatest such integers is not needed.
-/
noncomputable section
namespace Hickerson.Gain
open Real

private def b : ℕ → ℕ
  | 3 => 2236067
  | 4 => 3464101
  | 5 => 4582575
  | 6 => 5656854
  | 7 => 6708203
  | 8 => 7745966
  | 9 => 8774964
  | 10 => 9797958
  | _ => 0

/-- J_{jm} divided by 9N². -/
private def cert (m : ℕ) (j : Bool) : ℝ :=
  if m ≤ cutoff j then 2 * (x j ^ 2 - 1) * (m - 2 : ℝ) / 9
  else 4 * (x j * ((b m : ℝ) / 1000000) - m) / 9

set_option maxHeartbeats 1200000 in
private theorem table_check (m : ℕ) (h3 : 3 ≤ m) (h10 : m ≤ 10) :
    ((b m : ℝ) / 1000000)^2 ≤ (m : ℝ)^2 - 4 ∧
    rho * m - E m < (cert m true + cert m false) / 2 := by
  interval_cases m <;> norm_num [rho, E, cost, cert, cutoff, x, b]

private theorem cert_le (m : ℕ) (j : Bool) (h3 : 3 ≤ m) (h10 : m ≤ 10) :
    cert m j ≤ ordinary m j := by
  have h := Real.le_sqrt_of_sq_le (table_check m h3 h10).1
  have hx : 0 < x j := lt_trans zero_lt_one (x_gt_one j)
  rw [cert, ordinary, ite_eq_right (show ¬m ≤ 2 by omega)]
  split
  · exact le_rfl
  · linarith only [mul_le_mul_of_nonneg_left h hx.le]

private theorem small (m : ℕ) (h1 : 1 ≤ m) (h10 : m ≤ 10) :
    rho * m - E m ≤ (ordinary m true + ordinary m false) / 2 := by
  by_cases h3 : 3 ≤ m
  · linarith only [(table_check m h3 h10).2, cert_le m true h3 h10, cert_le m false h3 h10]
  · have h2 : m ≤ 2 := by omega
    interval_cases m <;> norm_num [rho, E, cost, ordinary]

theorem slope :
    2 * (x true + x false - 2) / 9 = rho + 13 / 4500000 := by norm_num [rho, x]

private theorem sqrt_step (t : ℝ) (ht : 2 ≤ t) :
    √(t^2 - 4) + 1 ≤ √((t+1)^2 - 4) := by
  have h0 : 0 ≤ t := by linarith
  have h : √(t^2 - 4) ≤ t := (Real.sqrt_le_left h0).mpr (by linarith)
  apply Real.le_sqrt_of_sq_le
  nlinarith [Real.sq_sqrt (show 0 ≤ t^2 - 4 by nlinarith)]

private theorem ordinary_step (m : ℕ) (j : Bool) (hm : 10 ≤ m) :
    ordinary m j + 4 * (x j - 1) / 9 ≤ ordinary (m + 1) j := by
  have hk : cutoff j < m := by cases j <;> norm_num [cutoff] <;> omega
  have hx : 0 < x j := lt_trans zero_lt_one (x_gt_one j)
  have ht : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  simp only [ordinary, ite_eq_right (show ¬ m ≤ 2 by omega),
    ite_eq_right (show ¬ m + 1 ≤ 2 by omega), ite_eq_right (not_le.mpr hk),
    ite_eq_right (show ¬ m + 1 ≤ cutoff j by omega), Nat.cast_add, Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left (sqrt_step m ht) hx.le]

private theorem constant_tail (m : ℕ) (hm : 10 ≤ m) : E m = 138 / 1000 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm, E]
  change (↑(138 : ℕ) : ℝ) / 1000 = _
  norm_num

theorem ordinary_average (m : ℕ) (hm : 1 ≤ m) :
    rho * m - E m ≤ (ordinary m true + ordinary m false) / 2 := by
  rcases le_total m 10 with h | h
  · exact small m hm h
  clear hm
  induction m, h using Nat.le_induction with
  | base => exact small 10 (by decide) (by decide)
  | succ m h ih =>
    rw [constant_tail m h] at ih
    rw [constant_tail (m+1) (by omega), Nat.cast_add, Nat.cast_one]
    linarith only [ih, slope, ordinary_step m true h, ordinary_step m false h]

theorem three_average (m : ℕ) (hm : 1 ≤ m) :
    rho * m - E m ≤ (atThree m true + atThree m false) / 2 + 211468 / 100000 := by
  by_cases h : m ≤ 4
  · interval_cases m <;> norm_num [rho, E, cost, atThree]
  · have h5 : (5 : ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
    have hE : 0 ≤ E m := by unfold E; positivity
    simp only [atThree, ite_eq_right h]
    norm_num [q, x, rho]
    linarith

/-- The inequality for one prime. The 2-loss is used only off the support
of Z. The 3-loss covers the unit case as well as both positive-m cases. -/
theorem average (p m : ℕ) (j : Bool) :
    rho * m - E m ≤ (g p m j + g p m (!j)) / 2 +
      (if p = 2 then 3 / 2 else 0) + (if p = 3 then 11 / 5 else 0) := by
  by_cases h0 : m = 0
  · subst m
    by_cases h2 : p = 2 <;> by_cases h3 : p = 3 <;>
      norm_num [g, E, cost, w, loss, h2, h3]
  have hm : 1 ≤ m := by omega
  by_cases hp : p = 3
  · subst p
    have h := three_average m hm
    cases j <;> norm_num [g, h0] <;> linarith
  · have h := ordinary_average m hm
    have h2 : (0 : ℝ) ≤ (if p = 2 then 3 / 2 else 0) := by split <;> norm_num
    cases j <;> simp only [g, ite_eq_right h0, ite_eq_right hp, Bool.not_true,
      Bool.not_false] <;> linarith

end Hickerson.Gain
