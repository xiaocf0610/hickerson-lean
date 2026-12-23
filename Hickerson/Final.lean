module

public import Hickerson.External
public import Hickerson.PointGlobal
public import Hickerson.Weights
public import Hickerson.Reduction
public import Hickerson.CutoffStrong
public import Hickerson.SmallIff
public import Hickerson.Large

@[expose] public section

/-!
# Products of consecutive composite integers in the factorial monoid

The theorems in this namespace have no remaining height, search,
or classification hypotheses. See also Hickerson.Audit for direct
statements in terms of factorials and the axiom check.
-/
namespace Hickerson.Final

set_option exponentiation.threshold 50000

/-- Proposition 2.1 with the constant 6 at both distances. -/
theorem pair : PairEstimate :=
  Point.pairEstimate cyclicHeight

/-- The two estimates of Lemma 4.1. -/
theorem weights : WeightBounds :=
  ⟨fun _ => weights_small, fun _ => weights_large⟩

/-- Proposition 4.2 in the real formulation, with a strengthened length bound. -/
theorem cutoff {n d : ℕ} (hc : Composite n d) (h : InCone n d) :
    n ≤ 10^10000 ∧ (97527 < n → d ≤ 14) := by
  obtain ⟨e, xs, hr⟩ := cone_to_power hc h
  rcases le_or_gt n 97527 with hn | hn
  · exact ⟨hn.trans (by decide +kernel), fun h' => (hn.not_gt h').elim⟩
  · have hmax := (cut pair weights hc hr hn).1
    exact ⟨hmax, fun _ => length_le_fourteen hc hr hn hmax⟩

/-- Section 5. Each of the 2,549 closed bands is checked on both sides. -/
theorem exclusion : LargeExclusion := by
  intro n d e xs hc hr lo hi hd
  exact Bands.large d hc.1 hd hc hr lo hi

theorem exclusion_cone {n d : ℕ} (hc : Composite n d)
    (hlo : 97528 ≤ n) (hhi : n ≤ 10^10000) (hd : d ≤ 19) : ¬ InCone n d := by
  intro h
  obtain ⟨e, xs, hr⟩ := cone_to_power hc h
  exact exclusion n d e xs hc hr hlo hhi hd

/-- All necessary conditions, with the analytic and finite inputs discharged. -/
theorem classification : Classification :=
  classify (Point.heightInput cyclicHeight) weights exclusion

/-- Theorem 1.1, including all exponents and the full multiplicity table. -/
theorem main : MainStatement :=
  main_of_classification classification

theorem cone_iff {n d : ℕ} (hc : Composite n d) :
    InCone n d ↔ (n = 9 ∧ d = 2) ∨ (n = 10 ∧ d = 3) ∨ (n = 16 ∧ d = 2) :=
  (main n d hc).1.trans (main n d hc).2.1

theorem power_iff {n d e : ℕ} {xs : List ℕ} (hc : Composite n d) :
    Represents n d e xs ↔
      Good n d ∧ 0 < e ∧ ∃ ys, table (W n d) e ys ∧ xs.Perm ys :=
  (main n d hc).2.2.2 e xs

/-- Corollary 1.2. All solutions in non-increasing order. -/
theorem hickerson :
    S = {(9,[7,3,3,2]), (10,[7,6]), (10,[7,5,3]), (16,[14,5,2])} :=
  Hickerson.hickerson classification

/-- Erdős problem 373 in the sorted-list convention. -/
theorem erdos_373 : S.Finite :=
  Hickerson.erdos_373 classification

theorem maximal_solution :
    (16,[14,5,2]) ∈ S ∧ ∀ s ∈ S, s.fst ≤ 16 :=
  Hickerson.maximal_solution classification

theorem suranyi :
    {(n,a,b) : ℕ × ℕ × ℕ | n.factorial = a.factorial * b.factorial ∧
      1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n} = {(10,7,6)} :=
  Hickerson.suranyi classification

/-- Corollary 1.3, with an explicit parametrization of every representation. -/
theorem powers {e n : ℕ} {xs : List ℕ} (he : 0 < e) :
    (n,xs) ∈ Powers e ↔
      (n = 9 ∧ ∃ j ≤ e / 2, xs = row9 e j) ∨
      (n = 10 ∧ ∃ j ≤ e, xs = row10 e j) ∨
      (n = 16 ∧ xs = row16 e) :=
  powers_iff classification he

theorem repeated_pairs {e n b : ℕ} (he : 0 < e) :
    (∃ xs, (n,xs) ∈ Powers e ∧ xs.headI = b) ↔
      (n,b) = (9,7) ∨ (n,b) = (10,7) ∨ (n,b) = (16,14) :=
  Hickerson.repeated_pairs classification he

theorem repeated {e n : ℕ} {xs : List ℕ} (he : 0 < e) (hr : (n,xs) ∈ Powers e) :
    xs.count xs.headI = e ∧
      ((n,xs.headI) = (9,7) ∨ (n,xs.headI) = (10,7) ∨ (n,xs.headI) = (16,14)) :=
  Hickerson.repeated classification he hr

theorem repeated_ncard {e : ℕ} (he : 0 < e) :
    (Powers e).ncard = e / 2 + e + 3 :=
  Hickerson.repeated_ncard classification he

#print axioms pair
#print axioms cutoff
#print axioms exclusion
#print axioms main
#print axioms hickerson
#print axioms repeated_ncard

end Hickerson.Final
