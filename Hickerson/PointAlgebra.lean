module

public import Hickerson.PointNorm
public import Mathlib.Tactic.LinearCombination
public import Hickerson.Gain
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

@[expose] public section

/-! The frame of two points and the singleton pair for the hexagonal cover. -/
noncomputable section
namespace Hickerson.Point
open Real

abbrev Q := AlgebraicClosure ℚ

variable {B C : ℕ} {b c : Q}

lemma image_sq {K : Type*} [Field K] (σ : Q →+* K) {z : Q} {n : ℕ}
    (hz : z ^ 2 = (n : Q)) : (σ z)^2 = (n : K) := by
  rw [← map_pow, hz, map_natCast]

lemma integers (hb : b^2 = (B : Q)) (hc : c^2 = (C : Q)) :
    IsIntegral ℤ (c+b) ∧ IsIntegral ℤ (c-b) := by
  have hb' : IsIntegral ℤ b := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [hb]; exact isIntegral_natCast _)
  have hc' : IsIntegral ℤ c := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [hc]; exact isIntegral_natCast _)
  exact ⟨hc'.add hb', hc'.sub hb'⟩

lemma hex_root : ∃ w : Q, w^2 + w + 1 = 0 := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : Q) (by decide : 0 < 2)
  refine ⟨(u - 1) / 2, ?_⟩
  linear_combination hu / 4

lemma point_nontrivial (h : Pair B C) (hb : b^2 = (B : Q)) (hc : c^2 = (C : Q)) :
    (c+b)/(c-b) ≠ 0 ∧ (c+b)/(c-b) ≠ 1 ∧ (c+b)/(c-b) ≠ -1 := by
  obtain ⟨h₁, h₂⟩ := components_ne h hb hc
  refine ⟨div_ne_zero h₁ h₂, ?_, ?_⟩
  · intro he
    have hz := (div_eq_iff h₂).mp he
    apply root_ne h.left hb
    linear_combination hz / 2
  · intro he
    have hz := (div_eq_iff h₂).mp he
    apply root_ne h.right hc
    linear_combination hz / 2

lemma conjugates (hb : b^2 = (B : Q)) (hc : c^2 = (C : Q)) (σ : Q →+* Q) :
    σ ((c+b)/(c-b)) = (c+b)/(c-b) ∨ σ ((c+b)/(c-b)) = ((c+b)/(c-b))⁻¹ := by
  rw [map_div₀, map_add, map_sub, inv_div]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((image_sq σ hb).trans hb.symm) with h₁ | h₁ <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((image_sq σ hc).trans hc.symm) with h₂ | h₂ <;>
      rw [h₁, h₂]
  · exact Or.inl rfl
  · right
    rw [show -c + b = -(c-b) by ring, show -c - b = -(c+b) by ring, neg_div_neg_eq]
  · right
    rw [sub_neg_eq_add, ← sub_eq_add_neg]
  · left
    rw [show -c + -b = -(c+b) by ring, show -c - -b = -(c-b) by ring, neg_div_neg_eq]

/-- Both implications in inverse stability follow from the stronger unconditional
stability under conjugation and inversion. Include the inverse even for a rational point. -/
lemma frame (h : Pair B C) (hb : b^2 = (B : Q)) (hc : c^2 = (C : Q)) :
    ∃ R : Finset Q, R.card = 2 ∧ (c+b)/(c-b) ∈ R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧
      ∀ t ∈ R, ∀ σ : Q →+* Q, σ t ∈ R ∧ (σ t)⁻¹ ∈ R := by
  classical
  let t := (c+b)/(c-b)
  obtain ⟨h₀, h₁, h₂⟩ := point_nontrivial h hb hc
  have ht : t⁻¹ ≠ t := by
    rw [Ne, inv_eq_self₀]
    exact not_or.mpr ⟨h₂, not_or.mpr ⟨h₀, h₁⟩⟩
  refine ⟨{t,t⁻¹}, by simp [ht.symm], by simp [t], ?_, ?_⟩
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact ⟨h₀, h₁, h₂⟩
    refine ⟨inv_ne_zero h₀, fun e => h₁ (inv_eq_one.mp e), fun e => h₂ ?_⟩
    simpa using congrArg Inv.inv e
  · intro u hu σ
    have hσ : σ t = t ∨ σ t = t⁻¹ := conjugates hb hc σ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl <;> rcases hσ with he | he <;> simp [map_inv₀, he]

lemma complex_bounds (h : Pair B C) (hb : b^2 = (B : Q)) (hc : c^2 = (C : Q))
    (σ : Q →+* ℂ) :
    0 < ‖σ (c+b)‖ ∧ 0 < ‖σ (c-b)‖ ∧
    ‖σ (c+b)‖ ≤ 2 * exp (log (↑(max B C) : ℝ) / 2) ∧
    ‖σ (c-b)‖ ≤ 2 * exp (log (↑(max B C) : ℝ) / 2) := by
  let r := exp (log (↑(max B C) : ℝ) / 2)
  have hpos : 0 < (↑(max B C) : ℝ) := by exact_mod_cast (h.left.trans_le (le_max_left _ _))
  have hr : r ^ 2 = (↑(max B C) : ℝ) := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log hpos]
  have aux {x : ℂ} {n : ℕ} (hx : x^2 = (n : ℂ)) (hle : n ≤ max B C) : ‖x‖ ≤ r := by
    have hsq : ‖x‖ ^ 2 ≤ r ^ 2 := by
      rw [← norm_pow, hx, Complex.norm_natCast, hr]
      exact_mod_cast hle
    exact le_of_sq_le_sq hsq (Real.exp_pos _).le
  rw [map_add, map_sub]
  have hb' := image_sq σ hb
  have hc' := image_sq σ hc
  obtain ⟨h₁, h₂⟩ := components_ne h hb' hc'
  have he := add_le_add (aux hc' (le_max_right _ _)) (aux hb' (le_max_left _ _))
  rw [← two_mul] at he
  exact ⟨norm_pos_iff.mpr h₁, norm_pos_iff.mpr h₂,
    (norm_add_le _ _).trans he, (norm_sub_le _ _).trans he⟩

lemma prime_sums {Z : ℕ} {G : ℕ → ℝ} (hg : ∀ p, p ∉ Gain.support Z → G p = 0) :
    (fun p : Nat.Primes => G p.val).HasFiniteSupport ∧
    (∑ᶠ p : Nat.Primes, G p.val * log p.val) = ∑ p ∈ Gain.support Z, G p * log p := by
  let s : Finset Nat.Primes := (Gain.support Z).subtype Nat.Prime
  have hsub : Function.support (fun p : Nat.Primes => G p.val) ⊆ (s : Set Nat.Primes) := by
    intro p hp
    exact Finset.mem_subtype.mpr (by_contra fun h => hp (hg _ h))
  refine ⟨s.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := s) ?_]
  · exact Finset.sum_subtype_of_mem (s := Gain.support Z) (fun p => G p * log p)
      (fun _ hp => Gain.support_prime hp)
  · intro p hp
    exact hsub (show G p.val ≠ 0 from fun h => hp (by simp [h]))

end Hickerson.Point
