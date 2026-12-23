module

public import Hickerson.Point
public import OAI.NumberTheory.Beal.Cyclic.Global
public import OAI.NumberTheory.Beal.Cyclic.Local

@[expose] public section

/-!
# Application of the OpenAI cyclic height inequality

The only upstream hypothesis in `heightInput` is the precise intermediate
theorem from OAI.NumberTheory.Beal.Main. No copy of its definitions is used.
-/
noncomputable section
namespace Hickerson.Point
open OAI.NumberTheory.Beal
open scoped OAI.NumberTheory.Beal.Cyclic
open Real

private lemma depth_hex (p : ℕ) (j : Bool) (s : ℝ) :
    Cyclic.Shape.hex.depth p j s = Gain.depth p j s := by
  cases j <;> by_cases h : p = 3 <;>
    norm_num [h, Cyclic.Shape.depth, Cyclic.Shape.vd, Cyclic.Shape.vf, Cyclic.Shape.wild,
      Cyclic.Shape.n, Gain.depth, Gain.w] <;> ring

private lemma flag_hex (p : ℕ) (j : Bool) :
    Cyclic.Shape.hex.vf p j = Gain.f p j := by
  cases j <;> rfl

private lemma score_hex (j : Bool) (c d : ℝ) :
    Cyclic.Shape.score Gain.q (Cyclic.Shape.hex.weightLog j) c d = Gain.phi j c d := by
  have hw : Cyclic.Shape.hex.weightLog j = Gain.weightLog j := by cases j <;> rfl
  rw [Cyclic.Shape.score, hw, Gain.phi_eq]
  ring

section Jets
variable {p B C : ℕ} [Fact p.Prime] {b c : Q}

theorem inactiveJet (h : Pair B C) (hb : b^2 = (B : Q)) (hc : c^2 = (C : Q))
    (σ : Q →+* PadicAlgCl p) (hm : (B*C).factorization p = 0 ∨ p = 3) :
    JExact (σ (c+b) / σ (c-b)) 0 (0 - Gain.loss p ((B*C).factorization p)) := by
  rw [map_add, map_sub]
  have hb' := image_sq σ hb
  have hc' := image_sq σ hc
  constructor
  · simp [VExact, norm_quotient h hb' hc']
  · intro J
    have hj : Estimates J.D := ⟨J.add, J.mul⟩
    simpa only [VBound, zero_sub, neg_neg] using hj.inactive h hb' hc' hm

theorem activeJet (h : Pair B C) (hb : b^2 = (B : Q)) (hc : c^2 = (C : Q))
    (σ : Q →+* PadicAlgCl p) (hm : 0 < (B*C).factorization p) :
    let s := ((B*C).factorization p : ℝ) / 2
    JBound (σ (c+b) / σ (c-b) - Cyclic.Shape.ε (decide (p ∣ B))) s (s-1) := by
  dsimp only
  rw [map_add, map_sub]
  have hb' := image_sq σ hb
  have hc' := image_sq σ hc
  constructor
  · change ‖(σ c + σ b)/(σ c - σ b) - Point.sign (decide (p ∣ B))‖ ≤ _
    rw [norm_flag h hb' hc' hm]
    exact Real.rpow_le_rpow_of_exponent_le (prime_real p).le (sub_le_self _ (v2_nonneg _))
  · intro J
    have hj : Estimates J.D := ⟨J.add, J.mul⟩
    exact hj.active h hb' hc' hm
end Jets

lemma bound_hex {p : Nat.Primes} {x : PadicAlgCl p.val} {g : ℝ}
    (h : Admissible x g) : Cyclic.Shape.Local .hex p Gain.q x g := by
  rcases h with ⟨δ, hδ, hx, hD, hg⟩ | ⟨j, s, hs, hx, hD, hg⟩
  · have hjet : JExact x 0 (0 - δ) := by
      constructor
      · simp [VExact, hx]
      · intro J
        simpa only [VBound, zero_sub, neg_neg] using hD J.D ⟨J.add, J.mul⟩
    refine .inactive hjet hδ ?_
    change g ≤ min (-(Gain.w p.val / 2))
      (Gain.w p.val / 2 - Gain.w p.val - δ + |(0 : ℝ)| / (↑(3 : ℕ) : ℝ))
    rw [Nat.cast_ofNat]
    apply le_min
    · linarith only [hg, min_le_left (0 : ℝ) (|(0 : ℝ)| / 3 - δ)]
    · linarith only [hg, min_le_right (0 : ℝ) (|(0 : ℝ)| / 3 - δ)]
  · have hjet : JBound (x - Cyclic.Shape.ε j) s (s-1) :=
      ⟨hx, fun J => hD J.D ⟨J.add, J.mul⟩⟩
    have hstrict : Cyclic.Shape.hex.vd p.val < s - Cyclic.Shape.hex.wild p.val := by
      change Gain.w p.val / 2 < s - Gain.w p.val
      linarith only [hs]
    rcases hg with hl | ⟨c, d, hd, hdc, hc, hd', hg⟩
    · refine .light j hjet hstrict ?_
      rw [flag_hex, depth_hex]
      exact hl
    · refine .active j c d hjet hstrict ?_ ?_ hd hdc ?_
      · rw [depth_hex]; exact hc
      · rw [depth_hex]; exact hd'
      · rw [flag_hex, score_hex]; exact hg

private lemma minimum_hex {p : ℕ} [Fact p.Prime] (x y : PadicAlgCl p) :
    Cyclic.Shape.hex.padMin x y = minimum x y := by
  simp only [Cyclic.Shape.padMin, Cyclic.Shape.n, Nat.cast_ofNat, Cyclic.padVal, minimum]

private lemma delta_hex : Cyclic.Shape.hex.delta = log 3 / 2 := by
  rw [Cyclic.Shape.delta, Cyclic.Shape.e, Nat.cast_one,
    show 4 - (1 : ℝ)^2 = 3 by norm_num, Real.log_sqrt (by norm_num)]

private lemma correction_hex : Cyclic.budget Gain.q = Gain.correction Gain.q := by
  unfold Cyclic.budget Gain.correction
  ring

/-- Use one index and the same gain at every embedding. Nonnegativity of the
local minimum lets us take the constant singleton witness d = g p. -/
theorem hexHeight_of_global (H : Cyclic.Global Cyclic.Shape.Local) : HexHeight := by
  intro w R a b A g cap hw hstable havoid hR hq hg hcap harch hloc hbudget
  have hw' : Cyclic.Shape.hex.Root w := by
    simpa [Cyclic.Shape.Root, Cyclic.Shape.e] using hw
  have hstable' : Cyclic.inverseStable w R := by
    intro t ht σ
    exact ⟨fun _ => (hstable t ht σ).1, fun _ => (hstable t ht σ).2⟩
  have h := H .hex w R (fun _ : Unit => a) (fun _ => b) Gain.q A g cap
    hw' hstable' havoid (fun _ => hR) hq hg hcap
    (fun _ σ => by simpa only [Cyclic.Shape.n, Nat.cast_ofNat] using harch σ)
    (by
      intro p σ
      obtain ⟨hlocal, hlo, hhi⟩ := hloc p σ
      refine ⟨fun _ => g p, fun _ => ⟨bound_hex hlocal, ?_⟩, ?_⟩
      · rw [minimum_hex]
        exact hhi
      · simpa [minimum_hex] using le_add_of_nonneg_right (a := g p) hlo)
    hbudget
  rw [delta_hex, correction_hex, Cyclic.Shape.n, Nat.cast_ofNat] at h
  exact h

theorem localHeightInput (H : Cyclic.Global Cyclic.Shape.Local) : Gain.LocalHeightInput :=
  localHeightInput_of_hex (hexHeight_of_global H)

theorem heightInput (H : Cyclic.Global Cyclic.Shape.Local) : Gain.HeightInput :=
  heightInput_of_hex (hexHeight_of_global H)

theorem pairEstimate (H : Cyclic.Global Cyclic.Shape.Local) : PairEstimate :=
  Gain.pair_of_height (heightInput H)

#print axioms heightInput
#print axioms pairEstimate

end Hickerson.Point
