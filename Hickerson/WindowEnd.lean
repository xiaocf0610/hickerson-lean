module

public import Hickerson.Defs
public import Hickerson.Terminal

@[expose] public section

/-!
# Eliminating the last three rows of Table 4

For integer powers the finite valuation calculation in `terminal_iff` rules
out 600, 6480 and 50400 at once.
-/

set_option autoImplicit false

namespace Hickerson

private theorem represented_candidate {n d e : ℕ} {xs : List ℕ}
    (hr : Represents n d e xs) (hw : candidate (W n d)) :
    W n d = 72 ∨ W n d = 720 ∨ W n d = 240 := by
  obtain ⟨_,_,_,_,_,h⟩ := (terminal_iff hw hr.1 hr.2.1).mp hr.2.2
  rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem small_end {n d e : ℕ} {xs : List ℕ} (_hc : Composite n d)
    (hr : Represents n d e xs)
    (hs : Good n d ∨ (n = 25 ∧ d = 2) ∨ (n = 81 ∧ d = 2) ∨ (n = 225 ∧ d = 2)) :
    Good n d := by
  rcases hs with hg | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hg
  all_goals
    have h := represented_candidate hr (by unfold candidate; decide)
    exact absurd h (by decide)

#print axioms small_end

end Hickerson
