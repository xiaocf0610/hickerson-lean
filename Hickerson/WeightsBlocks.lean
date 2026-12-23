module

public import Hickerson.WeightsChecks
public import Hickerson.WeightsTests

@[expose] public section

/-!
## Certified blocks

Only right endpoints are supplied. The next left endpoint is always
one greater than the preceding right endpoint. The kernel recomputes
the integer products and comparisons for every block.
-/

namespace Hickerson.Weights
open Real

theorem checked {t : ℕ → ℕ → Bool} {last a m : ℕ} {bs : List ℕ}
    (h : check t last bs a = true) (ha : 1 ≤ a) (hl : a ≤ m) (hu : m ≤ last) :
    ∃ i j, 1 ≤ i ∧ i ≤ m ∧ m ≤ j ∧ t i j = true := by
  induction bs generalizing a with
  | nil => simp [check] at h; omega
  | cons b bs ih =>
    rw [check, Bool.and_eq_true] at h
    by_cases hm : m ≤ b
    · exact ⟨a,b,ha,hl,hm,h.1⟩
    · exact ih h.2 (by omega) (by omega)

theorem finiteSmall {m : ℕ} (h : 2 ≤ m) (h' : m ≤ 8000) :
    F m < 4340 ∧ F m + 6 < 0.069 * max (66437 * log 2) (L m) := by
  obtain ⟨a,b,ha,ham,hmb,ht⟩ := checked smallChecks (by decide) h h'
  exact small_of_test ha ham hmb ht

theorem finiteLarge {m : ℕ} (h : 8000 < m) (h' : m < 40000) : F m < 0.0676 * L m := by
  obtain ⟨a,b,ha,ham,hmb,ht⟩ := checked largeChecks (by decide) h (by omega : m ≤ 39999)
  exact large_of_test ha ham hmb ht

end Hickerson.Weights
