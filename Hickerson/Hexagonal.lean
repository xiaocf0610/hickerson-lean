module

public import Hickerson.PointAlgebra
public import OAI.NumberTheory.Beal.Cyclic.Global
public import OAI.NumberTheory.Beal.Cyclic.Local
public import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

/-!
# The hexagonal height inequality (Theorem 2.2)

Here q is an arbitrary real number greater than one. The algebraic integers
need not come from a pair of square roots, and the inactive valuation s may
have either sign. We retain the quantifiers over all embeddings and all jets.
-/
noncomputable section
namespace Hickerson.Point
open OAI.NumberTheory.Beal
open scoped OAI.NumberTheory.Beal.Cyclic
open Real

namespace Hexagonal

def radius (q : ℝ) (short : Bool) : ℝ :=
  q * Gain.a short ^ ((1 : ℝ) / 4)

def phi (q : ℝ) (short : Bool) (c h : ℝ) : ℝ :=
  2 / (q - 1) * (√(radius q short * h * (2*c - h)) - c)

/-- The three alternatives of §2. The short flag is j = 0. -/
inductive Admissible {p : ℕ} [Fact p.Prime] (q : ℝ) (x : PadicAlgCl p) (g : ℝ) : Prop where
  | inactive (s δ : ℝ) (hδ : 0 ≤ δ) (h : JExact x s (s - δ))
      (hg : g ≤ -Gain.w p / 2 + min 0 (|s| / 3 - δ))
  | light (j : Bool) (s : ℝ) (hs : 3 * Gain.w p / 2 < s)
      (h : JBound (x - if j then 1 else -1) s (s - 1))
      (hg : g ≤ 2 * Gain.f p j + min 0 (Gain.depth p j s - 1))
  | active (j : Bool) (s c h : ℝ) (hs : 3 * Gain.w p / 2 < s)
      (hx : JBound (x - if j then 1 else -1) s (s - 1))
      (h₀ : 0 ≤ h) (hh : h ≤ c) (hc : c ≤ Gain.depth p j s) (hd : h ≤ Gain.depth p j s - 1)
      (hg : g ≤ 2 * Gain.f p j + phi q j c h)

private lemma score (q : ℝ) (hq : 1 < q) (j : Bool) (c h : ℝ) :
    Cyclic.Shape.score q (Cyclic.Shape.hex.weightLog j) c h = phi q j c h := by
  have hq' := zero_lt_one.trans hq
  have ha : 0 < Gain.a j := by cases j <;> norm_num [Gain.a]
  have hw : Cyclic.Shape.hex.weightLog j = log ((Gain.a j)⁻¹) / 4 := by
    cases j <;> norm_num [Cyclic.Shape.weightLog, Gain.a]
  have hfac : exp (-Cyclic.Shape.hex.weightLog j / 2) * √q = √(radius q j) := by
    rw [hw, Real.log_inv, radius, Real.sqrt_mul hq'.le, mul_comm (√q)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le, Real.rpow_def_of_pos ha]
    congr 1
    ring
  have hr : 0 ≤ radius q j := by unfold radius; positivity
  rw [Cyclic.Shape.score, hfac, phi, mul_assoc (radius q j), Real.sqrt_mul hr]
  ring

private lemma depth (p : ℕ) (j : Bool) (s : ℝ) :
    Cyclic.Shape.hex.depth p j s = Gain.depth p j s := by
  cases j <;> by_cases hp : p = 3 <;>
    norm_num [hp, Cyclic.Shape.depth, Cyclic.Shape.vd, Cyclic.Shape.vf, Cyclic.Shape.wild,
      Cyclic.Shape.n, Gain.depth, Gain.w] <;> ring

private lemma det (p : ℕ) (s : ℝ) :
    Cyclic.Shape.hex.vd p < s - Cyclic.Shape.hex.wild p ↔ 3 * Gain.w p / 2 < s := by
  change Gain.w p / 2 < s - Gain.w p ↔ _
  constructor <;> intro h <;> linarith

private lemma flag (p : ℕ) (j : Bool) :
    Cyclic.Shape.hex.vf p j = Gain.f p j := by cases j <;> rfl

private lemma inactive (p : ℕ) (s δ : ℝ) :
    min (-Cyclic.Shape.hex.vd p)
      (Cyclic.Shape.hex.vd p - Cyclic.Shape.hex.wild p - δ + |s| / Cyclic.Shape.hex.n) =
    -Gain.w p / 2 + min 0 (|s| / 3 - δ) := by
  change min (-(Gain.w p / 2)) (Gain.w p / 2 - Gain.w p - δ + |s| / (↑(3 : ℕ) : ℝ)) = _
  rw [Nat.cast_ofNat, ← min_add_add_left, add_zero]
  congr 1 <;> ring

/-- Exact identification of the local hypotheses for the hexagonal shape. -/
theorem admissible_iff {q g : ℝ} (hq : 1 < q) {p : Nat.Primes} {x : PadicAlgCl p.val} :
    Admissible q x g ↔ Cyclic.Shape.Local .hex p q x g := by
  constructor
  · intro H
    cases H with
    | inactive s δ hδ h hg =>
      exact .inactive h hδ (by rw [inactive]; exact hg)
    | light j s hs h hg =>
      exact .light j h ((det _ _).mpr hs) (by rw [flag, depth]; exact hg)
    | active j s c h hs hx h₀ hh hc hd hg =>
      exact .active j c h hx ((det _ _).mpr hs) (by rw [depth]; exact hc)
        (by rw [depth]; exact hd) h₀ hh (by rw [flag, score q hq]; exact hg)
  · intro H
    cases H with
    | inactive h hδ hg =>
      rw [inactive] at hg
      exact .inactive _ _ hδ h hg
    | light j h hs hg =>
      rw [flag, depth] at hg
      exact .light j _ ((det _ _).mp hs) h hg
    | active j c h hx hs hc hd h₀ hh hg =>
      rw [depth] at hc hd
      rw [flag, score q hq] at hg
      exact .active j _ c h ((det _ _).mp hs) hx h₀ hh hc hd hg

/-- The image of an algebraic integer lies in the valuation ring. -/
lemma integral_norm {p : ℕ} [Fact p.Prime] (σ : Q →+* PadicAlgCl p) {a : Q}
    (ha : IsIntegral ℤ a) : ‖σ a‖ ≤ 1 := by
  let v := (PadicAlgCl.valued p).v
  have hai : IsIntegral ℤ (σ a) := ha.map σ.toIntAlgHom
  have hai' : IsIntegral v.integer (σ a) := hai.tower_top
  have hv := (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp hai'
  exact hv

lemma integral_padVal {p : ℕ} [Fact p.Prime] (σ : Q →+* PadicAlgCl p) {a : Q}
    (ha : IsIntegral ℤ a) : 0 ≤ Cyclic.padVal (σ a) :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (integral_norm σ ha)))
    (Real.log_pos (prime_real p)).le

private lemma inverse_pair {t : Q} (ht : t ≠ 0) (h₁ : t ≠ 1) (h₂ : t ≠ -1)
    (hσ : ∀ σ : Q →+* Q, σ t = t ∨ σ t = t⁻¹) (w : Q) :
    ∃ R : Finset Q, R.card = 2 ∧ t ∈ R ∧ Cyclic.inverseStable w R ∧
      ∀ u ∈ R, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1 := by
  classical
  have hne : t⁻¹ ≠ t := by
    rw [Ne, inv_eq_self₀]
    exact not_or.mpr ⟨h₂, not_or.mpr ⟨ht, h₁⟩⟩
  refine ⟨{t,t⁻¹}, by simp [hne.symm], by simp, ?_, ?_⟩
  · intro u hu σ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl <;> rcases hσ σ with he | he <;> simp [map_inv₀, he]
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact ⟨ht, h₁, h₂⟩
    refine ⟨inv_ne_zero ht, fun e => h₁ (inv_eq_one.mp e), fun e => h₂ ?_⟩
    simpa using congrArg Inv.inv e

end Hexagonal

/-- Theorem 2.2. The image of t is taken under each embedding separately.
Only the upper bound on the local minimum is supplied as a hypothesis. -/
def Hexagonal : Prop :=
  ∀ (q : ℝ), 1 < q →
  ∀ (α β : Q), α ≠ 0 → β ≠ 0 → IsIntegral ℤ α → IsIntegral ℤ β →
    α / β ≠ 1 → α / β ≠ -1 →
    (∀ σ : Q →+* Q, σ (α/β) = α/β ∨ σ (α/β) = (α/β)⁻¹) →
  ∀ (g cap : Nat.Primes → ℝ) (A : ℝ), g.HasFiniteSupport → cap.HasFiniteSupport →
    (∀ (p : Nat.Primes) (σ : Q →+* PadicAlgCl p.val),
      Hexagonal.Admissible q (σ (α/β)) (g p) ∧
      2 / (3 : ℝ) * min (Cyclic.padVal (σ α)) (Cyclic.padVal (σ β)) ≤ cap p) →
    9 + Cyclic.primeSum cap ≤ A →
    (∀ σ : Q →+* ℂ, log (‖σ α‖ ^ ((2:ℝ)/3) + ‖σ β‖ ^ ((2:ℝ)/3)) ≤ A) →
    Cyclic.primeSum g ≤ A + log 3 / 2 + max 0 (log 3 + Gain.correction q)

theorem hexagonal_of_global (H : Cyclic.Global Cyclic.Shape.Local) : Hexagonal := by
  intro q hq α β ha hb hα hβ h₁ h₂ hσ g cap A hg hcap hlocal hbudget harch
  obtain ⟨w, hw⟩ := hex_root
  have hw' : Cyclic.Shape.hex.Root w := by simpa [Cyclic.Shape.Root, Cyclic.Shape.e] using hw
  obtain ⟨R, hcard, hmem, hstable, havoid⟩ :=
    Hexagonal.inverse_pair (div_ne_zero ha hb) h₁ h₂ hσ w
  have h := H .hex w R (fun _ : Unit => α) (fun _ => β) q A g cap
    hw' hstable havoid (fun _ => hmem) hq hg hcap
    (fun _ σ => by simpa only [Cyclic.Shape.n, Nat.cast_ofNat] using harch σ)
    (by
      intro p σ
      obtain ⟨hjet, hhi⟩ := hlocal p σ
      rw [map_div₀] at hjet
      have hlo : 0 ≤ Cyclic.Shape.hex.padMin (σ α) (σ β) := by
        apply mul_nonneg (by positivity)
        exact le_min (Hexagonal.integral_padVal σ hα) (Hexagonal.integral_padVal σ hβ)
      refine ⟨fun _ => g p,
        fun _ => ⟨(Hexagonal.admissible_iff hq).mp hjet, ?_⟩, ?_⟩
      · simpa only [Cyclic.Shape.padMin, Cyclic.Shape.n, Nat.cast_ofNat] using hhi
      · simpa using le_add_of_nonneg_right (a := g p) hlo)
    hbudget
  have hδ : Cyclic.Shape.hex.delta = log 3 / 2 := by
    rw [Cyclic.Shape.delta, Cyclic.Shape.e, Nat.cast_one,
      show 4 - (1 : ℝ)^2 = 3 by norm_num, Real.log_sqrt (by norm_num)]
  have hq' : Cyclic.budget q = Gain.correction q := by
    unfold Cyclic.budget Gain.correction
    ring
  rw [hδ, hq', Cyclic.Shape.n, hcard, Nat.cast_ofNat, Nat.cast_ofNat,
    mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  exact h

#print axioms hexagonal_of_global

end Hickerson.Point
