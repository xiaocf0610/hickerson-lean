module

public import Hickerson.PointAlgebra
public import Hickerson.PointLocal

@[expose] public section

/-!
# The singleton hexagonal specialization in §2

`HexHeight` is a sufficient instance of the cyclic inequality, with one pair
and the paper's fixed q. The implication from OAI's Cyclic.Global Shape.Local
is proved separately in Hickerson.PointGlobal, using the original imports.
-/
noncomputable section
namespace Hickerson.Point
open Real

/-- The only inactive valuation needed is zero. Both other branches use the
same estimate for the distance to a flag, including its strict depth test. -/
def Admissible {p : ℕ} [Fact p.Prime] (x : PadicAlgCl p) (g : ℝ) : Prop :=
  (∃ δ : ℝ, 0 ≤ δ ∧ ‖x‖ = 1 ∧
    (∀ D, Estimates (p := p) D → ‖D x‖ ≤ (p : ℝ) ^ δ) ∧
    g ≤ -Gain.w p / 2 + min 0 (|(0 : ℝ)| / 3 - δ)) ∨
  (∃ (j : Bool) (s : ℝ), 3 * Gain.w p / 2 < s ∧
    ‖x - sign j‖ ≤ (p : ℝ) ^ (-s) ∧
    (∀ D, Estimates (p := p) D → ‖D (x - sign j)‖ ≤ (p : ℝ) ^ (-(s-1))) ∧
    (g ≤ 2 * Gain.f p j + min 0 (Gain.depth p j s - 1) ∨ Gain.admissibleA p j s g))

lemma admissible {B C p : ℕ} [Fact p.Prime] {b c : PadicAlgCl p} {g : ℝ}
    (h : Pair B C) (hb : b^2 = (B : PadicAlgCl p)) (hc : c^2 = (C : PadicAlgCl p))
    (hg : Gain.LocalTest p ((B*C).factorization p) (decide (p ∣ B)) g) :
    Admissible ((c + b) / (c - b)) g := by
  rcases hg with ⟨hcase, hδ, hg⟩ | ⟨hm, hs, hg⟩
  · exact Or.inl ⟨_, hδ, norm_quotient h hb hc,
      fun _ j => j.inactive h hb hc (hcase.imp_right And.left), hg⟩
  refine Or.inr ⟨decide (p ∣ B), _, hs, ?_, fun _ j => j.active h hb hc hm, ?_⟩
  · rw [norm_flag h hb hc hm]
    exact Real.rpow_le_rpow_of_exponent_le (prime_real p).le (sub_le_self _ (v2_nonneg _))
  · simpa only [Gain.admissibleA, Gain.phi_eq] using hg

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

def minimum {p : ℕ} [Fact p.Prime] (x y : PadicAlgCl p) : ℝ :=
  2 / (3 : ℝ) * min (-log ‖x‖ / log p) (-log ‖y‖ / log p)

def primeSum (g : Nat.Primes → ℝ) : ℝ :=
  ∑ᶠ p : Nat.Primes, g p * log p.val

/-- A singleton with cap and gain of finite support. We supply the stronger
unconditional stability and prove the lower bound on the local minimum too.
The upstream implication is proved by `hexHeight_of_global`. -/
def HexHeight : Prop :=
  ∀ (w : Q) (R : Finset Q) (a b : Q) (A : ℝ) (g cap : Nat.Primes → ℝ),
    w ^ 2 + w + 1 = 0 →
    (∀ t ∈ R, ∀ σ : Q →+* Q, σ t ∈ R ∧ (σ t)⁻¹ ∈ R) →
    (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) →
    a / b ∈ R → 1 < Gain.q →
    g.HasFiniteSupport → cap.HasFiniteSupport →
    (∀ σ : Q →+* ℂ, log (‖σ a‖ ^ ((2:ℝ)/3) + ‖σ b‖ ^ ((2:ℝ)/3)) ≤ A) →
    (∀ (p : Nat.Primes) (σ : Q →+* PadicAlgCl p.val),
      Admissible (σ a / σ b) (g p) ∧
      0 ≤ minimum (σ a) (σ b) ∧ minimum (σ a) (σ b) ≤ cap p) →
    9 + primeSum cap ≤ A →
    primeSum g ≤ A + log 3 / 2 + max 0 (log (3 * (R.card : ℝ) / 2) + Gain.correction Gain.q)

theorem localHeightInput_of_hex (H : HexHeight) : Gain.LocalHeightInput := by
  intro B C hB hC hcop h₁ h₂ G A hq hG htest hcap harch
  have h : Pair B C := ⟨hB, hC, hcop, h₁, h₂⟩
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (B : Q) (by decide : 0 < 2)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (C : Q) (by decide : 0 < 2)
  obtain ⟨R, hcard, hR, havoid, hstable⟩ := frame h hb hc
  obtain ⟨w, hw⟩ := hex_root
  obtain ⟨hf, hsum⟩ := prime_sums hG
  have hweight : ∀ p, p ∉ Gain.support (B*C) → Gain.budgetWeight p = 0 := by
    intro p hp
    have hne : p ≠ 2 := fun he => hp (by simp [Gain.support, he])
    simp [Gain.budgetWeight, hne]
  obtain ⟨hf', hsum'⟩ := prime_sums hweight
  have harch' : ∀ σ : Q →+* ℂ,
      log (‖σ (c+b)‖ ^ ((2:ℝ)/3) + ‖σ (c-b)‖ ^ ((2:ℝ)/3)) ≤ A := by
    intro σ
    obtain ⟨ha, hd, ha', hd'⟩ := complex_bounds h hb hc σ
    exact harch _ _ ha hd ha' hd'
  have hloc : ∀ (p : Nat.Primes) (σ : Q →+* PadicAlgCl p.val),
      Admissible (σ (c+b) / σ (c-b)) (G p.val) ∧
      0 ≤ minimum (σ (c+b)) (σ (c-b)) ∧
      minimum (σ (c+b)) (σ (c-b)) ≤ Gain.budgetWeight p.val := by
    intro p σ
    rw [map_add, map_sub]
    have hb' := image_sq σ hb
    have hc' := image_sq σ hc
    exact ⟨admissible h hb' hc' (htest _ p.property), padMin_bounds h hb' hc'⟩
  have H' := H w R (c+b) (c-b) A _ _ hw hstable havoid hR hq hf hf' harch' hloc
    (by rw [primeSum, hsum']; exact hcap)
  rw [primeSum, hsum, hcard, Nat.cast_ofNat, mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)] at H'
  exact H'

theorem heightInput_of_hex (H : HexHeight) : Gain.HeightInput :=
  Gain.height_of_local_height (localHeightInput_of_hex H)

end Hickerson.Point
