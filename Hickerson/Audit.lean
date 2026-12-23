module

public import Hickerson.Final
public import Hickerson.Hexagonal
public import Hickerson.Slices
public import Hickerson.RealWindow
public import Lean.Util.CollectAxioms
meta import Lean.Util.CollectAxioms

@[expose] public section

/-!
# Entry point for verification

The first three statements below use only standard Lean and Mathlib terms
in their types. This makes the meanings of the interval, the cone, the
factorial monoid, and the ordering conventions directly inspectable.
Every public conclusion listed at the end is checked for extra axioms.
-/
namespace Hickerson.Paper

theorem intervals (n d : ℕ) (hd : 2 ≤ d) (hlt : d < n)
    (hc : ∀ k : ℕ, n - d < k → k ≤ n → ¬ k.Prime) :
    let W := n.factorial / (n-d).factorial
    let cone := ∃ s : Finset ℕ, (∀ u ∈ s, 2 ≤ u) ∧ ∃ a : ℕ → ℝ,
      (∀ u ∈ s, 0 ≤ a u) ∧ ∀ p : ℕ, p.Prime →
        (W.factorization p : ℝ) = ∑ u ∈ s, a u * (u.factorial.factorization p : ℝ)
    let power := fun e : ℕ => ∃ xs : List ℕ, (∀ u ∈ xs, 2 ≤ u) ∧
      (xs.map Nat.factorial).prod = W ^ e
    let good := (n = 9 ∧ d = 2) ∨ (n = 10 ∧ d = 3) ∨ (n = 16 ∧ d = 2)
    (cone ↔ ∃ e : ℕ, 0 < e ∧ power e) ∧ ((∃ e : ℕ, 0 < e ∧ power e) ↔ good) ∧
      (good → ∀ e : ℕ, 0 < e → power e) := by
  rw [← Nat.descFactorial_eq_div hlt.le]
  have h := Final.main n d ⟨hd,hlt,hc⟩
  have hex : (∃ (e : ℕ) (xs : List ℕ), Represents n d e xs) ↔
      ∃ e : ℕ, 0 < e ∧ ∃ xs : List ℕ, (∀ u ∈ xs, 2 ≤ u) ∧
        (xs.map Nat.factorial).prod = n.descFactorial d ^ e := by
    constructor
    · rintro ⟨e,xs,he,hxs,hval⟩
      exact ⟨e,he,xs,hxs,hval⟩
    · rintro ⟨e,he,xs,hxs,hval⟩
      exact ⟨e,xs,he,hxs,hval⟩
  refine ⟨h.1.trans hex, hex.symm.trans h.2.1, ?_⟩
  intro good e he
  obtain ⟨xs,_,hxs,hval⟩ := h.2.2.1 good e he
  exact ⟨xs,hxs,hval⟩

theorem four :
    {(n,xs) : ℕ × List ℕ | n.factorial = (xs.map Nat.factorial).prod ∧
      xs.Pairwise (· ≥ ·) ∧ xs.headI < n - 1 ∧ ∀ a ∈ xs, 1 < a} =
    {(9,[7,3,3,2]), (10,[7,6]), (10,[7,5,3]), (16,[14,5,2])} :=
  Final.hickerson

theorem count (e : ℕ) (he : 0 < e) :
    {(n,xs) : ℕ × List ℕ | n.factorial ^ e = (xs.map Nat.factorial).prod ∧
      xs.Pairwise (· ≥ ·) ∧ xs.headI < n - 1 ∧ (∀ a ∈ xs, 1 < a) ∧
      e ≤ xs.count xs.headI}.ncard = e / 2 + e + 3 :=
  Final.repeated_ncard he

/-- The general single-point specialization, independent of our choice of B and C. -/
theorem hexagonal : Point.Hexagonal :=
  Point.hexagonal_of_global cyclicHeight

#print axioms intervals
#print axioms four
#print axioms count
#print axioms hexagonal

open Lean in
run_cmd do
  let checked := [``cyclicHeight, ``hexagonal, ``Final.pair, ``Final.weights,
    ``Final.cutoff, ``Final.exclusion, ``Final.exclusion_cone, ``small_iff, ``length_sharp,
    ``Final.classification, ``Final.main, ``Final.cone_iff, ``Final.power_iff,
    ``Final.hickerson, ``Final.erdos_373, ``Final.maximal_solution, ``Final.suranyi,
    ``Final.powers, ``Final.repeated_pairs, ``Final.repeated, ``Final.repeated_ncard,
    ``intervals, ``four, ``count, ``Hickerson.Sweep.slices, ``Hickerson.real_window]
  for decl in checked do
    let deps ← Lean.collectAxioms decl
    for dep in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "unexpected axiom {dep} in {decl}"
  logInfo m!"Axiom audit passed for {checked.length} declarations."

end Hickerson.Paper
