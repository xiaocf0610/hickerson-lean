module

public import Hickerson.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

noncomputable section
namespace Hickerson

def V (Z : ℕ) : ℝ :=
  ∑ p ∈ Z.primeFactors, E (Z.factorization p) * Real.log (p : ℝ)

def F (m : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (m+1)).filter Nat.Prime, E (m/p) * Real.log (p : ℝ)

def PairEstimate : Prop :=
  ∀ B C : ℕ, 0 < B → 0 < C → B.Coprime C →
    1 ≤ Nat.dist B C → Nat.dist B C ≤ 2 →
    (69:ℝ)/1000 * Real.log (↑(B*C) : ℝ) < V (B*C) + 6

end Hickerson
end
