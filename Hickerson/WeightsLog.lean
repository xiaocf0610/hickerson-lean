module

public import Hickerson.AnalyticDefs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Elementary bounds used in the proof of the prime-weight estimates.
The two sides of the factorial estimate follow by summing the tangent
inequality for the logarithm in opposite directions.
-/

namespace Hickerson.Weights
open Real
noncomputable section

def L (m : ℕ) := log (m.factorial : ℝ)

theorem log_bounds {x : ℕ} (hx : 0 < x) :
    x.log2 * log 2 ≤ log (x : ℝ) ∧ log (x : ℝ) ≤ (x.log2 + 1 : ℝ) * log 2 := by
  rw [Nat.log2_eq_log_two, ← log_pow, ← Nat.cast_succ, ← log_pow]
  constructor
  · exact log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hx.ne')
  · exact log_le_log (by positivity) (by exact_mod_cast (Nat.lt_pow_succ_log_self
      (by decide : 1 < 2) x).le)

theorem log_mul_diff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne', mul_sub x (y / x), mul_div_cancel₀ _ hx.ne', mul_one] at h
  exact h

theorem fac_est {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * (log n - 1) + 1 ≤ L n ∧ L n ≤ (n : ℝ) * (log n - 1) + log n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp [L]
  | succ n hn ih =>
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hs : 0 < (n : ℝ) + 1 := by positivity
    have he : L (n+1) = log ((n : ℝ)+1) + L n := by
      rw [L, L, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
        log_mul hs.ne' (by exact_mod_cast n.factorial_ne_zero)]
    rw [he, Nat.cast_succ]
    constructor
    · linarith only [ih.1, log_mul_diff hn' hs]
    · linarith only [ih.2, log_mul_diff hs hn']

theorem L_mono : Monotone L := by
  intro n m h
  exact log_le_log (by exact_mod_cast Nat.factorial_pos n)
    (by exact_mod_cast Nat.factorial_le h)

theorem L_div {m d : ℕ} (hd : 0 < d) (h : d ≤ m) :
    let A := (m : ℝ) / d * (log m - log d - 1)
    A - log m ≤ L (m / d) ∧ L (m / d) ≤ A + log m + 1 := by
  let n := m / d
  let x := (m : ℝ) / d
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hm : 0 < (m : ℝ) := by exact_mod_cast hd.trans_le h
  have hn : 1 ≤ n := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (n : ℝ) ≤ x := (le_div_iff₀ hd').mpr (by exact_mod_cast Nat.div_mul_le_self m d)
  have hnx : x ≤ n + (1 : ℝ) := by
    apply (div_le_iff₀ hd').mpr
    exact_mod_cast (Nat.lt_mul_div_succ m hd).le.trans_eq (mul_comm _ _)
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hx₀ := hn₀.trans_le hx
  have hxm : x ≤ m := div_le_self hm.le (by exact_mod_cast hd)
  have hc : log x = log m - log d := log_div hm.ne' hd'.ne'
  have hp := log_nonneg hn'
  have hq := log_nonneg (hn'.trans hx)
  have hf := fac_est hn
  dsimp only
  rw [← hc]
  change x * (log x - 1) - log m ≤ L n ∧ L n ≤ x * (log x - 1) + log m + 1
  constructor
  · linarith only [hf.1, log_mul_diff hn₀ hx₀, log_le_log hx₀ hxm,
      mul_le_mul_of_nonneg_right hnx hq]
  · linarith only [hf.2, log_mul_diff hx₀ hn₀, log_le_log hn₀ (hx.trans hxm),
      mul_le_mul_of_nonneg_right hx hp]

end
end Hickerson.Weights
