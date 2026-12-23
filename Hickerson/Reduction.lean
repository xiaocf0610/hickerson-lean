module

public import Hickerson.Cone
public import Hickerson.Gain
public import Hickerson.Interval
public import Hickerson.WindowBinary
public import Hickerson.WindowEnd
public import Hickerson.Small
public import Hickerson.Cutoff
public import Hickerson.Conclusions

@[expose] public section

/-!
## From the analytic estimates and the finite exclusion to the classification

The proofs in this file keep every outstanding input explicit. No proposition
is introduced as an axiom, and the final application must supply each input.
-/
namespace Hickerson

def WeightBounds : Prop :=
  (∀ m : ℕ, 2 ≤ m → m ≤ 8000 →
    F m < 4340 ∧ F m + 6 < 0.069 * max (66437 * Real.log 2) (Real.log m.factorial)) ∧
  (∀ m : ℕ, 8000 < m → F m < 0.0676 * Real.log m.factorial)

def LargeExclusion : Prop :=
  ∀ (n d e : ℕ) (xs : List ℕ), Composite n d → Represents n d e xs →
    97528 ≤ n → n ≤ 10^10000 → d ≤ 19 → False

/-- This part of the classification uses no height result. -/
theorem bounded {n d e : ℕ} {xs : List ℕ} (hc : Composite n d)
    (hr : Represents n d e xs) (hn : n ≤ 97527) : Good n d := by
  obtain ⟨_,_,h⟩ := window hc hr
  exact small_end hc hr (small_cases hc h.prime h.dvd hn)

/-- The explicit endpoint and length bounds apply simultaneously for every e. -/
theorem cut {n d e : ℕ} {xs : List ℕ} (pair : PairEstimate) (weights : WeightBounds)
    (hc : Composite n d) (hr : Represents n d e xs) (hn : 97527 < n) :
    n ≤ 10^10000 ∧ d ≤ 19 := by
  obtain ⟨P,_,h⟩ := window hc hr
  obtain ⟨hs,hs₂⟩ := interval_bound pair hc h.prime h.dvd
  have hb := binary_bound hc hr (by omega : 64 ≤ n) (Nat.le_pow_clog (by decide : 1 < 2) n)
  exact cutoff_of_estimates hn hc.1 hc.gap h.dvd hb hs hs₂
    (weights.1 P h.prime.1.two_le) (weights.2 P)

theorem classify (height : Gain.HeightInput) (weights : WeightBounds)
    (exclude : LargeExclusion) : Classification := by
  intro n d e xs hc hr
  rcases le_or_gt n 97527 with hn|hn
  · exact bounded hc hr hn
  · obtain ⟨hc₁,hc₂⟩ := cut (Gain.pair_of_height height) weights hc hr hn
    exact (exclude n d e xs hc hr hn hc₁ hc₂).elim

/-- Exact statement of the three-way equivalence and the lists of all powers. -/
def MainStatement : Prop :=
  ∀ n d : ℕ, Composite n d →
    (InCone n d ↔ ∃ (e : ℕ) (xs : List ℕ), Represents n d e xs) ∧
    ((∃ (e : ℕ) (xs : List ℕ), Represents n d e xs) ↔ Good n d) ∧
    (Good n d → ∀ e : ℕ, 0 < e → ∃ xs, Represents n d e xs) ∧
    (∀ (e : ℕ) (xs : List ℕ), Represents n d e xs ↔
      Good n d ∧ 0 < e ∧ ∃ ys, table (W n d) e ys ∧ xs.Perm ys)

theorem cone_iff_power {n d : ℕ} (hc : Composite n d) :
    InCone n d ↔ ∃ (e : ℕ) (xs : List ℕ), Represents n d e xs := by
  refine ⟨cone_to_power hc, ?_⟩
  rintro ⟨_,_,hr⟩
  exact power_to_cone hc hr

theorem main_of_classification (h : Classification) : MainStatement := by
  intro n d hc
  refine ⟨cone_iff_power hc, ⟨?_,?_⟩, good_represents, fun _ _ => all_powers_iff h hc⟩
  · rintro ⟨e,xs,hr⟩
    exact h n d e xs hc hr
  · intro hg
    exact ⟨1,good_represents hg 1 (by decide)⟩

/-- An unconditional version of the interval assertion for the whole small range. -/
theorem bounded_cone {n d : ℕ} (hc : Composite n d) (hn : n ≤ 97527) :
    InCone n d ↔ Good n d := by
  rw [cone_iff_power hc]
  constructor
  · rintro ⟨_,_,h⟩
    exact bounded hc h hn
  · intro hg
    exact ⟨1,good_represents hg 1 (by decide)⟩

#print axioms bounded_cone
#print axioms classify
#print axioms main_of_classification

end Hickerson
