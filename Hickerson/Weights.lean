module

public import Hickerson.WeightsBlocks
public import Hickerson.WeightsTail

@[expose] public section

/-!
# Lemma 4.1. Bounds for the prime weights

We combine an exact integer verification on 54 blocks with an analytic
estimate for all m ≥ 40000. Both parts use only elementary estimates
on logarithms of factorials.
-/

namespace Hickerson

theorem weights_small {m : ℕ} (h : 2 ≤ m) (h' : m ≤ 8000) :
    F m < 4340 ∧ F m + 6 < 0.069 * max (66437 * Real.log 2) (Real.log m.factorial) :=
  Weights.finiteSmall h h'

theorem weights_large {m : ℕ} (h : 8000 < m) : F m < 0.0676 * Real.log m.factorial := by
  rcases lt_or_ge m 40000 with hm|hm
  · exact Weights.finiteLarge h hm
  · exact Weights.tail hm

end Hickerson
