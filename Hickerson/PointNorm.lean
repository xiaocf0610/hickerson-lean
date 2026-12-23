module

public import Hickerson.PointJets
public import Mathlib.Data.Nat.Dist

@[expose] public section

/-! The two norms at any finite place, including the ramified case at two. -/
noncomputable section
namespace Hickerson.Point

structure Pair (B C : ℕ) : Prop where
  left : 0 < B
  right : 0 < C
  cop : B.Coprime C
  lo : 1 ≤ Nat.dist B C
  hi : Nat.dist B C ≤ 2

variable {B C p : ℕ}

lemma Pair.ne (h : Pair B C) : B ≠ C := by
  intro he
  have hlo := h.lo
  rw [Nat.dist_eq_zero he] at hlo
  omega

lemma Pair.not_both (h : Pair B C) (hp : p.Prime) (hb : p ∣ B) (hc : p ∣ C) : False :=
  hp.not_dvd_one (h.cop.gcd_eq_one ▸ Nat.dvd_gcd hb hc)

lemma Pair.odd (h : Pair B C) (hd : Nat.dist B C = 2) : ¬ 2 ∣ B * C := by
  intro h2
  have hor := Nat.prime_two.dvd_mul.mp h2
  unfold Nat.dist at hd
  exact h.not_both Nat.prime_two (by omega) (by omega)

lemma root_ne {K : Type*} [Field K] [CharZero K] {n : ℕ} {x : K}
    (hn : 0 < n) (hx : x^2 = (n : K)) : x ≠ 0 := by
  intro e
  rw [e, zero_pow (by decide : 2 ≠ 0)] at hx
  exact (Nat.cast_ne_zero.mpr hn.ne' : (n : K) ≠ 0) hx.symm

lemma components_ne {K : Type*} [Field K] [CharZero K] {b c : K}
    (h : Pair B C) (hb : b^2 = (B : K)) (hc : c^2 = (C : K)) :
    c + b ≠ 0 ∧ c - b ≠ 0 := by
  have h0 : (c + b) * (c - b) ≠ 0 := by
    rw [← sq_sub_sq, hc, hb]
    exact sub_ne_zero.mpr (Nat.cast_injective.ne h.ne.symm)
  exact ⟨left_ne_zero_of_mul h0, right_ne_zero_of_mul h0⟩

def v2 (p : ℕ) : ℝ := if p = 2 then 1 else 0
def level (p B C : ℕ) : ℝ := if Nat.dist B C = 2 then v2 p / 2 else 0

lemma v2_nonneg (p : ℕ) : 0 ≤ v2 p := by unfold v2; split <;> norm_num

lemma level_bounds (p B C : ℕ) : 0 ≤ level p B C ∧ level p B C ≤ v2 p / 2 := by
  have : 0 ≤ v2 p / 2 := div_nonneg (v2_nonneg p) (by norm_num)
  unfold level
  split
  · exact ⟨this, le_rfl⟩
  · exact ⟨le_rfl, this⟩

lemma Pair.level_zero (h : Pair B C) (hm : 0 < (B*C).factorization p) : level p B C = 0 := by
  by_cases hd : Nat.dist B C = 2
  · have hp : p ≠ 2 := fun e => h.odd hd (e ▸ Nat.dvd_of_factorization_pos hm.ne')
    simp [level, hd, v2, hp]
  simp [level, hd]

variable [hp : Fact p.Prime] {b c : PadicAlgCl p}

lemma norm_two (p : ℕ) [hp : Fact p.Prime] :
    ‖(2 : PadicAlgCl p)‖ = (p : ℝ) ^ (-v2 p) := by
  by_cases h : p = 2
  · subst p
    simpa [v2, Real.rpow_neg_one] using norm_prime 2
  have hcop : p.Coprime 2 := (Nat.coprime_primes hp.out Nat.prime_two).mpr h
  simpa [v2, h] using norm_unit hcop

lemma norm_half {x : PadicAlgCl p} {s : ℝ}
    (h : ‖x‖ * ‖x‖ = (p : ℝ) ^ (-s)) : ‖x‖ = (p : ℝ) ^ (-(s / 2)) := by
  have hpos : 0 < (p : ℝ) := zero_lt_one.trans (prime_real p)
  have hs : ((p : ℝ) ^ (-(s / 2))) * (p : ℝ) ^ (-(s / 2)) = (p : ℝ) ^ (-s) := by
    rw [← Real.rpow_add hpos, show -(s / 2) + -(s / 2) = -s by ring]
  nlinarith only [h, hs, norm_nonneg x, Real.rpow_pos_of_pos hpos (-(s / 2))]

lemma norm_root {n : ℕ} {x : PadicAlgCl p} (hn : 0 < n) (hx : x^2 = (n : PadicAlgCl p)) :
    ‖x‖ = (p : ℝ) ^ (-((n.factorization p : ℝ) / 2)) := by
  apply norm_half
  rw [← norm_mul, ← sq, hx, norm_nat p hn.ne']

lemma root_le_one {n : ℕ} {x : PadicAlgCl p} (hx : x^2 = (n : PadicAlgCl p)) : ‖x‖ ≤ 1 := by
  have h := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) n
  rw [← hx, norm_pow] at h
  nlinarith

/-- For distance two, the sum has norm at most the product of the norms.
Both norms are at most one, so the ultrametric inequality gives equality of
the two norms. This avoids any choice of a uniformizer in the algebraic closure. -/
lemma norm_components (h : Pair B C) (hb : b^2 = (B : PadicAlgCl p))
    (hc : c^2 = (C : PadicAlgCl p)) :
    ‖c + b‖ = (p : ℝ) ^ (-level p B C) ∧ ‖c - b‖ = (p : ℝ) ^ (-level p B C) := by
  have h₁ : ‖c + b‖ ≤ 1 :=
    (PadicAlgCl.isNonarchimedean p _ _).trans (max_le (root_le_one hc) (root_le_one hb))
  have h₂ : ‖c - b‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (PadicAlgCl.isNonarchimedean p _ _).trans
      (max_le (root_le_one hc) (by rw [norm_neg]; exact root_le_one hb))
  have hmul : ‖c + b‖ * ‖c - b‖ = ‖(Nat.dist B C : PadicAlgCl p)‖ := by
    rw [← norm_mul, ← sq_sub_sq, hc, hb]
    rcases le_total B C with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle, Nat.cast_sub hle]
    · rw [Nat.dist_eq_sub_of_le_right hle, Nat.cast_sub hle, norm_sub_rev]
  by_cases hd : Nat.dist B C = 2
  · rw [hd, Nat.cast_ofNat] at hmul
    have hsum : ‖c + b + (c - b)‖ ≤ ‖c + b‖ * ‖c - b‖ := by
      rw [hmul, show c + b + (c - b) = 2*c by ring, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (root_le_one hc)
    have aux {x y : PadicAlgCl p} (hxy : ‖x + y‖ ≤ ‖y‖) : ‖x‖ ≤ ‖y‖ := by
      have hz := PadicAlgCl.isNonarchimedean p (x + y) (-y)
      rw [add_neg_cancel_right, norm_neg] at hz
      exact hz.trans (max_le hxy le_rfl)
    have heq : ‖c + b‖ = ‖c - b‖ := by
      apply le_antisymm (aux (hsum.trans (mul_le_of_le_one_left (norm_nonneg _) h₁)))
      apply aux
      rw [add_comm]
      exact hsum.trans (mul_le_of_le_one_right (norm_nonneg _) h₂)
    rw [← heq, level, ite_eq_left hd]
    rw [← heq, norm_two] at hmul
    exact ⟨norm_half hmul, norm_half hmul⟩
  have hdist : Nat.dist B C = 1 := by
    have hlo := h.lo
    have hhi := h.hi
    omega
  rw [hdist, Nat.cast_one, norm_one] at hmul
  simp only [level, ite_eq_right hd, neg_zero, Real.rpow_zero]
  exact ⟨le_antisymm h₁ (hmul.ge.trans (mul_le_of_le_one_right (norm_nonneg _) h₂)),
    le_antisymm h₂ (hmul.ge.trans (mul_le_of_le_one_left (norm_nonneg _) h₁))⟩

end Hickerson.Point
