module

public import Hickerson.Small
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

/-!
# Verification of the six surviving windows

For each row, the divisibility W ∣ (P!)^4 suffices to certify the upper bound
on prime factors. The exponent 4 is only used for these six certificates.
-/

set_option autoImplicit false
namespace Hickerson

private theorem verify_row {n d : ℕ} (P : ℕ)
    (cert : 2 ≤ d ∧ d < n ∧ (∀ i : Fin d, ¬ (n - i.val).Prime) ∧
      P.Prime ∧ P ∣ W n d ∧ W n d ∣ P.factorial ^ 4 ∧ P.factorial ∣ W n d) :
    Composite n d ∧ ∃ p, LargestPrime (W n d) p ∧ p.factorial ∣ W n d := by
  obtain ⟨hd, hdn, hc, hp, hw, hu, hf⟩ := cert
  refine ⟨⟨hd, hdn, ?_⟩, P, ⟨hp, hw, ?_⟩, hf⟩
  · intro k hk hkn
    have h := hc ⟨n-k, by omega⟩
    change ¬ (n - (n-k)).Prime at h
    rwa [Nat.sub_sub_self hkn] at h
  · intro q hq hqw
    exact hq.dvd_factorial.mp (hq.dvd_of_dvd_pow (hqw.trans hu))

/-- The exact classification in the small-range computation. -/
theorem small_iff {n d : ℕ} (hn : n ≤ 97527) :
    (Composite n d ∧ ∃ P, LargestPrime (W n d) P ∧ P.factorial ∣ W n d) ↔
    Small.Six n d := by
  constructor
  · rintro ⟨hc, P, hp, hf⟩
    exact small_cases hc hp hf hn
  · rintro (hg | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact verify_row 3 (by decide +kernel)
      · exact verify_row 5 (by decide +kernel)
      · exact verify_row 5 (by decide +kernel)
    · exact verify_row 5 (by decide +kernel)
    · exact verify_row 5 (by decide +kernel)
    · exact verify_row 7 (by decide +kernel)

#print axioms small_iff
end Hickerson
