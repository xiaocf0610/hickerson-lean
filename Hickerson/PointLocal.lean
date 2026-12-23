module

public import Hickerson.PointNorm
public import Hickerson.GainLocal

@[expose] public section

/-! Jet estimates on both branches, uniform in the choices of roots. -/
noncomputable section
namespace Hickerson.Point
open Real
variable {p B C : ℕ} [hp : Fact p.Prime] {b c : PadicAlgCl p}

def baseLoss (m : ℕ) : ℝ := if m = 0 then 0 else 1

private lemma baseLoss_nonneg (m : ℕ) : 0 ≤ baseLoss m := by
  unfold baseLoss
  split <;> norm_num

lemma norm_quotient (h : Pair B C) (hb : b^2 = (B : PadicAlgCl p))
    (hc : c^2 = (C : PadicAlgCl p)) : ‖(c + b) / (c - b)‖ = 1 := by
  obtain ⟨ha, hd⟩ := norm_components h hb hc
  rw [norm_div, ha, hd, div_self (Real.rpow_pos_of_pos (zero_lt_one.trans (prime_real p)) _).ne']

lemma norm_padVal {x : PadicAlgCl p} {s : ℝ} (hx : ‖x‖ = (p : ℝ) ^ (-s)) :
    -log ‖x‖ / log p = s := by
  rw [hx, Real.log_rpow (zero_lt_one.trans (prime_real p)), neg_mul, neg_neg,
    mul_div_cancel_right₀ _ (Real.log_pos (prime_real p)).ne']

lemma padMin_bounds (h : Pair B C) (hb : b^2 = (B : PadicAlgCl p))
    (hc : c^2 = (C : PadicAlgCl p)) :
    let z := 2 / (3 : ℝ) * min (-log ‖c + b‖ / log p) (-log ‖c - b‖ / log p)
    0 ≤ z ∧ z ≤ if p = 2 then 1 / 3 else 0 := by
  obtain ⟨ha, hd⟩ := norm_components h hb hc
  obtain ⟨hlo, hhi⟩ := level_bounds p B C
  dsimp only
  rw [norm_padVal ha, norm_padVal hd, min_self]
  unfold v2 at hhi
  split <;> split at hhi <;> first | contradiction | constructor <;> linarith

namespace Estimates
variable {D : PadicAlgCl p → ℂ_[p]} (j : Estimates D)
include j

private lemma root_bound {n m : ℕ} {x : PadicAlgCl p} (hn : 0 < n)
    (hx : x^2 = (n : PadicAlgCl p)) (hle : n.factorization p ≤ m) :
    Rel D x ((p : ℝ) ^ (baseLoss m + v2 p)) := by
  have hp0 := zero_lt_one.trans (prime_real p)
  have h : Rel D (x^2) ((p : ℝ) ^ baseLoss m) := by
    rw [hx]
    by_cases hm : m = 0
    · have hzero : n.factorization p = 0 := by omega
      simpa [Rel, norm_nat p hn.ne', hzero, baseLoss, hm] using j.nat n
    · simpa [baseLoss, hm] using j.nat_rel hn.ne'
  have hk := Real.one_le_rpow (prime_real p).le (baseLoss_nonneg m)
  have hr := j.root hk (root_ne hn hx) h
  rw [norm_two, Real.rpow_neg hp0.le, div_inv_eq_mul, ← Real.rpow_add hp0] at hr
  exact hr

private lemma components_bound (h : Pair B C) (hb : b^2 = (B : PadicAlgCl p))
    (hc : c^2 = (C : PadicAlgCl p)) :
    let k := (p : ℝ) ^ (baseLoss ((B*C).factorization p) + v2 p)
    ‖D (c + b)‖ ≤ k ∧ ‖D (c - b)‖ ≤ k := by
  let k := (p : ℝ) ^ (baseLoss ((B*C).factorization p) + v2 p)
  have hk : 1 ≤ k := Real.one_le_rpow (prime_real p).le
    (add_nonneg (baseLoss_nonneg _) (v2_nonneg _))
  have hm : (B*C).factorization p = B.factorization p + C.factorization p := by
    rw [Nat.factorization_mul h.left.ne' h.right.ne']; rfl
  have hb' : ‖D b‖ ≤ k :=
    (j.root_bound (m := (B*C).factorization p) h.left hb (by omega)).trans
      (mul_le_of_le_one_left (zero_le_one.trans hk) (root_le_one hb))
  have hc' : ‖D c‖ ≤ k :=
    (j.root_bound (m := (B*C).factorization p) h.right hc (by omega)).trans
      (mul_le_of_le_one_left (zero_le_one.trans hk) (root_le_one hc))
  exact ⟨j.sum ((root_le_one hc).trans hk) ((root_le_one hb).trans hk) hc' hb',
    j.diff ((root_le_one hc).trans hk) ((root_le_one hb).trans hk) hc' hb'⟩

/-- The unit case and the small exceptional powers at three. -/
lemma inactive (h : Pair B C) (hb : b^2 = (B : PadicAlgCl p))
    (hc : c^2 = (C : PadicAlgCl p)) (hm : (B*C).factorization p = 0 ∨ p = 3) :
    ‖D ((c + b) / (c - b))‖ ≤ (p : ℝ) ^ Gain.loss p ((B*C).factorization p) := by
  have hpos := zero_lt_one.trans (prime_real p)
  let m := (B*C).factorization p
  have hle : baseLoss m + v2 p ≤ -level p B C + Gain.loss p m := by
    have hbnd := (level_bounds p B C).2
    by_cases hm0 : m = 0
    · by_cases hp2 : p = 2 <;>
        norm_num [baseLoss, v2, Gain.loss, hp2, hm0] at hbnd ⊢ <;> linarith
    · have hp3 := hm.resolve_left hm0
      have hp2 : p ≠ 2 := by omega
      norm_num [baseLoss, v2, Gain.loss, hp2, hm0] at hbnd ⊢
      linarith
  have hl : 0 ≤ Gain.loss p m := by unfold Gain.loss; split_ifs <;> norm_num
  have hrel {x : PadicAlgCl p} (hx : ‖x‖ = (p : ℝ) ^ (-level p B C))
      (hD : ‖D x‖ ≤ (p : ℝ) ^ (baseLoss m + v2 p)) : Rel D x ((p : ℝ) ^ Gain.loss p m) := by
    rw [Rel, hx, ← Real.rpow_add hpos]
    exact hD.trans (Real.rpow_le_rpow_of_exponent_le (prime_real p).le hle)
  obtain ⟨ha, hd⟩ := norm_components h hb hc
  obtain ⟨ha', hd'⟩ := j.components_bound h hb hc
  have ht := j.quot (Real.one_le_rpow (prime_real p).le hl) (components_ne h hb hc).2
    (hrel ha ha') (hrel hd hd')
  rw [Rel, norm_quotient h hb hc, one_mul] at ht
  exact ht

end Estimates

def sign (short : Bool) : PadicAlgCl p := if short then 1 else -1

private lemma flag_formula (h : Pair B C) (hb : b^2 = (B : PadicAlgCl p))
    (hc : c^2 = (C : PadicAlgCl p)) :
    (c+b)/(c-b) - sign (decide (p ∣ B)) = 2 * (if p ∣ B then b else c) / (c-b) := by
  have hd := (components_ne h hb hc).2
  rw [div_sub' hd]
  by_cases hpB : p ∣ B <;> simp [sign, hpB] <;> ring

private lemma flag_root (h : Pair B C) (hb : b^2 = (B : PadicAlgCl p))
    (hc : c^2 = (C : PadicAlgCl p)) (hm : 0 < (B*C).factorization p) :
    ∃ n : ℕ, 0 < n ∧ (if p ∣ B then b else c)^2 = (n : PadicAlgCl p) ∧
      n.factorization p = (B*C).factorization p := by
  by_cases hpB : p ∣ B
  · refine ⟨B, h.left, by rw [ite_eq_left hpB, hb], ?_⟩
    exact (Nat.factorization_eq_of_coprime_left h.cop
      ((Nat.mem_primeFactorsList h.left.ne').mpr ⟨hp.out, hpB⟩)).symm
  have hpC := (hp.out.dvd_mul.mp (Nat.dvd_of_factorization_pos hm.ne')).resolve_left hpB
  refine ⟨C, h.right, by rw [ite_eq_right hpB, hc], ?_⟩
  exact (Nat.factorization_eq_of_coprime_right h.cop
    ((Nat.mem_primeFactorsList h.right.ne').mpr ⟨hp.out, hpC⟩)).symm

lemma norm_flag (h : Pair B C) (hb : b^2 = (B : PadicAlgCl p))
    (hc : c^2 = (C : PadicAlgCl p)) (hm : 0 < (B*C).factorization p) :
    ‖(c+b)/(c-b) - sign (decide (p ∣ B))‖ =
      (p : ℝ) ^ (-(((B*C).factorization p : ℝ)/2) - v2 p) := by
  obtain ⟨n, hn, hx, he⟩ := flag_root h hb hc hm
  rw [flag_formula h hb hc, norm_div, (norm_components h hb hc).2, h.level_zero hm, neg_zero,
    Real.rpow_zero, div_one, norm_mul, norm_two, norm_root hn hx, he,
    ← Real.rpow_add (zero_lt_one.trans (prime_real p))]
  congr 1
  ring

/-- In the distance to the chosen sign, the numerator contributes a factor
of 2. Its norm cancels exactly the loss from differentiating a square root. -/
lemma Estimates.active {D : PadicAlgCl p → ℂ_[p]} (j : Estimates D) (h : Pair B C)
    (hb : b^2 = (B : PadicAlgCl p)) (hc : c^2 = (C : PadicAlgCl p))
    (hm : 0 < (B*C).factorization p) :
    ‖D ((c+b)/(c-b) - sign (decide (p ∣ B)))‖ ≤
      (p : ℝ) ^ (-(((B*C).factorization p : ℝ) / 2 - 1)) := by
  let K := (p : ℝ) ^ ((1 : ℝ) + v2 p)
  have hK : 1 ≤ K := Real.one_le_rpow (prime_real p).le (add_nonneg zero_le_one (v2_nonneg _))
  have hpos := zero_lt_one.trans (prime_real p)
  have ht : Rel D 2 K := by
    unfold Rel K
    rw [norm_two, ← Real.rpow_add hpos, show -v2 p + (1 + v2 p) = 1 by ring, Real.rpow_one]
    simpa using (j.nat 2).trans (prime_real p).le
  have hd : Rel D (c-b) K := by
    rw [Rel, (norm_components h hb hc).2, h.level_zero hm, neg_zero, Real.rpow_zero, one_mul]
    simpa [K, baseLoss, hm.ne'] using (j.components_bound h hb hc).2
  obtain ⟨n, hn, hx, he⟩ := flag_root h hb hc hm
  have hx' : Rel D (if p ∣ B then b else c) K := by
    simpa [K, baseLoss, hm.ne'] using
      j.root_bound (m := (B*C).factorization p) hn hx he.le
  have ht' := j.quot hK (components_ne h hb hc).2 (j.prod hK ht hx') hd
  rw [Rel, ← flag_formula h hb hc, norm_flag h hb hc hm] at ht'
  unfold K at ht'
  rw [← Real.rpow_add hpos] at ht'
  exact ht'.trans_eq (by congr 1; ring)

end Hickerson.Point
