module

public import Hickerson.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
The numerical part of the local height estimates in Proposition 2.1.
The flag `short = true` is the paper's j = 0. We choose the lower bounds
themselves as the gains, so that they need no further rounding.
-/
noncomputable section
namespace Hickerson.Gain
open Real

def q : ℝ := 13 / 4
def rho : ℝ := 23567 / 100000
def a (short : Bool) : ℝ := if short then 3 / 4 else 1 / 12
def r (short : Bool) : ℝ := q * √(√(a short))
def x (short : Bool) : ℝ := if short then 1739099 / 1000000 else 1321429 / 1000000
def cutoff (short : Bool) : ℕ := if short then 3 else 7

theorem q_gt_one : 1 < q := by norm_num [q]

theorem r_eq (j : Bool) : r j = q * a j ^ ((1 : ℝ) / 4) := by
  have ha : 0 ≤ a j := by cases j <;> norm_num [a]
  rw [r, sqrt_eq_rpow, sqrt_eq_rpow, ← Real.rpow_mul ha]
  norm_num

theorem x_gt_one (j : Bool) : 1 < x j := by cases j <;> norm_num [x]

theorem x_lt_radius (j : Bool) : x j < √(r j) := by
  have hq : 0 < q := lt_trans zero_lt_one q_gt_one
  apply Real.lt_sqrt_of_sq_lt
  rw [r, mul_comm, ← div_lt_iff₀ hq]
  apply Real.lt_sqrt_of_sq_lt
  apply Real.lt_sqrt_of_sq_lt
  cases j <;> norm_num [q, a, x]

def w (p : ℕ) : ℝ := if p = 3 then 1 else 0
def f (p : ℕ) (short : Bool) : ℝ := if short then w p / 2 else 0
def depth (p : ℕ) (short : Bool) (s : ℝ) : ℝ :=
  s - (if short then 3 / 2 else 1 / 2) * w p
def phi (short : Bool) (c h : ℝ) : ℝ :=
  2 / (q - 1) * (√(r short * h * (2 * c - h)) - c)

/-- Case (A) after the jet estimate has supplied s and s-1. -/
def admissibleA (p : ℕ) (j : Bool) (s gain : ℝ) : Prop :=
  ∃ c h : ℝ, 0 ≤ h ∧ h ≤ c ∧ c ≤ depth p j s ∧ h ≤ depth p j s - 1 ∧
    gain ≤ 2 * f p j + phi j c h

def ordinary (m : ℕ) (j : Bool) : ℝ :=
  if m ≤ 2 then (m : ℝ) / 2 - 1
  else if m ≤ cutoff j then 2 * (x j ^ 2 - 1) * (m - 2 : ℝ) / 9
  else 4 * (x j * √((m : ℝ)^2 - 4) - m) / 9

def atThree (m : ℕ) (j : Bool) : ℝ :=
  if m ≤ 4 then -(3 / 2) else ((m : ℝ) - 5) * (x j - 1) / (q - 1)

/-- Only case (I) uses this loss. -/
def loss (p m : ℕ) : ℝ :=
  if m = 0 then (if p = 2 then 3 / 2 else 0) else 1

def g (p m : ℕ) (j : Bool) : ℝ :=
  if m = 0 then -w p / 2 - loss p m
  else if p = 3 then atThree m j else ordinary m j

private theorem phi_lower (j : Bool) (c h : ℝ) :
    2 / (q - 1) * (x j * √(h * (2 * c - h)) - c) ≤ phi j c h := by
  have hr : 0 ≤ r j := by unfold r q; positivity
  rw [phi, mul_assoc (r j), Real.sqrt_mul hr]
  have hq : 0 < q - 1 := sub_pos.mpr q_gt_one
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_right (x_lt_radius j).le (sqrt_nonneg _)) le_rfl)
    (by positivity)

private theorem first_choice (p m : ℕ) (j : Bool) (hp : p ≠ 3)
    (hm : 3 ≤ m) (hk : m ≤ cutoff j) :
    admissibleA p j ((m : ℝ) / 2) (ordinary m j) := by
  let h := (m : ℝ) / 2 - 1
  let c := (1 + x j ^ 2) * h / 2
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hh : 0 ≤ h := by unfold h; linarith
  have hx : 0 < x j := lt_trans zero_lt_one (x_gt_one j)
  have hc : h ≤ c := by
    unfold c
    nlinarith [mul_nonneg (show 0 ≤ x j ^ 2 - 1 by nlinarith [x_gt_one j]) hh]
  have htop : c ≤ (m : ℝ) / 2 := by
    unfold c h
    cases j
    · have hu : (m : ℝ) ≤ 7 := by exact_mod_cast (show m ≤ 7 from hk)
      norm_num [x]
      linarith
    · have hu : (m : ℝ) ≤ 3 := by exact_mod_cast (show m ≤ 3 from hk)
      norm_num [x]
      linarith
  have hd : depth p j ((m : ℝ) / 2) = (m : ℝ) / 2 := by simp [depth, w, hp]
  refine ⟨c, h, hh, hc, htop.trans hd.ge, by rw [hd], ?_⟩
  have heq : h * (2 * c - h) = (x j * h)^2 := by unfold c; ring
  have hl := phi_lower j c h
  rw [heq, Real.sqrt_sq (by positivity)] at hl
  have hf : f p j = 0 := by simp [f, w, hp]
  rw [ordinary, ite_eq_right (by omega), ite_eq_left hk, hf, mul_zero, zero_add]
  apply le_trans _ hl
  unfold q c h
  exact le_of_eq (by ring)

private theorem second_choice (p m : ℕ) (j : Bool) (hp : p ≠ 3)
    (hm : 3 ≤ m) (hk : ¬ m ≤ cutoff j) :
    admissibleA p j ((m : ℝ) / 2) (ordinary m j) := by
  let c := (m : ℝ) / 2
  let h := c - 1
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hh : 0 ≤ h := by unfold h c; linarith
  have hc : h ≤ c := by unfold h; linarith
  have hd : depth p j c = c := by simp [depth, w, hp]
  refine ⟨c, h, hh, hc, hd.ge, by rw [hd], ?_⟩
  have heq : h * (2 * c - h) = ((m : ℝ)^2 - 4) * (1 / 2)^2 := by unfold h c; ring
  have hl := phi_lower j c h
  rw [heq, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by norm_num)] at hl
  have hf : f p j = 0 := by simp [f, w, hp]
  rw [ordinary, ite_eq_right (by omega), ite_eq_right hk, hf, mul_zero, zero_add]
  apply le_trans _ hl
  unfold q c
  exact le_of_eq (by ring)

theorem ordinary_A (p m : ℕ) (j : Bool) (hp : p ≠ 3) (hm : 3 ≤ m) :
    admissibleA p j ((m : ℝ) / 2) (ordinary m j) := by
  by_cases hk : m ≤ cutoff j
  · exact first_choice p m j hp hm hk
  · exact second_choice p m j hp hm hk

theorem three_A (m : ℕ) (j : Bool) (hm : 5 ≤ m) :
    admissibleA 3 j ((m : ℝ) / 2) (atThree m j) := by
  let h := ((m : ℝ) - 5) / 2
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hh : 0 ≤ h := by unfold h; linarith
  have hd : h ≤ depth 3 j ((m : ℝ) / 2) - 1 := by
    unfold h
    cases j <;> norm_num [depth, w] <;> linarith
  refine ⟨h, h, hh, le_rfl, by linarith, hd, ?_⟩
  have hl := phi_lower j h h
  rw [show h * (2 * h - h) = h^2 by ring, Real.sqrt_sq hh] at hl
  have hf : 0 ≤ f 3 j := by cases j <;> norm_num [f, w]
  rw [atThree, ite_eq_right (by omega)]
  apply le_trans _ (hl.trans (le_add_of_nonneg_left (by positivity)))
  unfold q h
  exact le_of_eq (by ring)

/-- Numerical alternatives (I), (L), (A), including their strict depth test.
The jet assertions required by the height theorem are separate inputs. -/
theorem local_bound (p m : ℕ) (j : Bool) :
    ((m = 0 ∨ (p = 3 ∧ m ≤ 4)) ∧ 0 ≤ loss p m ∧
      g p m j ≤ -w p / 2 + min 0 (|(0 : ℝ)| / 3 - loss p m)) ∨
    (0 < m ∧ 3 * w p / 2 < (m : ℝ) / 2 ∧
      (g p m j ≤ 2 * f p j + min 0 (depth p j ((m : ℝ) / 2) - 1) ∨
       admissibleA p j ((m : ℝ) / 2) (g p m j))) := by
  by_cases h0 : m = 0
  · subst m
    have h : 0 ≤ loss p 0 := by simp [loss]; split <;> norm_num
    refine Or.inl ⟨Or.inl rfl, h, ?_⟩
    simp [g, min_eq_right (neg_nonpos.mpr h), sub_eq_add_neg]
  have hm : 0 < m := by omega
  have hm' : 0 < (m : ℝ) := by positivity
  by_cases hp : p = 3
  · subst p
    by_cases h4 : m ≤ 4
    · left
      refine ⟨Or.inr ⟨rfl, h4⟩, ?_, ?_⟩ <;> norm_num [g, loss, w, atThree, h0, h4]
    · have h5 : (5 : ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
      right
      refine ⟨hm, by norm_num [w]; linarith, Or.inr ?_⟩
      simpa [g, h0] using three_A m j (by omega)
  right
  refine ⟨hm, by simp [w, hp, hm'], ?_⟩
  simp only [g, ite_eq_right h0, ite_eq_right hp]
  by_cases h2 : m ≤ 2
  · left
    have hm2 : (m : ℝ) ≤ 2 := by exact_mod_cast h2
    have hf : f p j = 0 := by simp [f, w, hp]
    simp [hf, ordinary, h2, depth, w, hp, min_eq_right (show (m : ℝ) / 2 - 1 ≤ 0 by linarith)]
  · exact Or.inr (ordinary_A p m j hp (by omega))

end Hickerson.Gain


