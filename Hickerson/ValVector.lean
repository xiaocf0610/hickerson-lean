module

public import Hickerson.Defs

@[expose] public section

/-! The integer valuation equations and list witnesses are equivalent.
No ordering or distinctness of the factorial indices is needed. -/

namespace Hickerson
open Finset

variable {n d e : ℕ} {xs : List ℕ}

private theorem expand_mults (s : Finset ℕ) (a : ℕ → ℕ) :
    ∃ xs : List ℕ, (∀ u ∈ xs, u ∈ s) ∧
      (xs.map Nat.factorial).prod = ∏ u ∈ s, u.factorial ^ a u := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | @insert u s hu ih =>
    obtain ⟨xs, hxs, hv⟩ := ih
    refine ⟨List.replicate (a u) u ++ xs, ?_, ?_⟩
    · intro v h
      rcases List.mem_append.mp h with h | h
      · exact mem_insert.mpr (.inl (List.mem_replicate.mp h).2)
      · exact mem_insert.mpr (.inr (hxs v h))
    · rw [List.map_append, List.prod_append, hv, prod_insert hu,
        List.map_replicate, List.prod_replicate]

private theorem mults_val (s : Finset ℕ) (a : ℕ → ℕ) (p : ℕ) :
    (∏ u ∈ s, u.factorial ^ a u).factorization p =
      ∑ u ∈ s, a u * u.factorial.factorization p := by
  rw [Nat.factorization_prod_apply (fun u _ => pow_ne_zero _ u.factorial_ne_zero)]
  simp [Nat.factorization_pow]

/-- Expand the integer coefficients and use uniqueness of prime factorization. -/
theorem mults_to_list (hc : Composite n d) (he : 0 < e)
    (s : Finset ℕ) (hs : ∀ u ∈ s, 2 ≤ u) (a : ℕ → ℕ)
    (ha : ∀ p : ℕ, p.Prime →
      e * (W n d).factorization p = ∑ u ∈ s, a u * u.factorial.factorization p) :
    ∃ xs, Represents n d e xs := by
  obtain ⟨xs, hxs, hv⟩ := expand_mults s a
  refine ⟨xs, he, fun u hu => hs u (hxs u hu), ?_⟩
  rw [hv]
  have hw : W n d ≠ 0 := (Nat.descFactorial_pos.mpr hc.2.1.le).ne'
  have hprod : (∏ u ∈ s, u.factorial ^ a u) ≠ 0 :=
    prod_ne_zero_iff.mpr fun u _ => pow_ne_zero _ u.factorial_ne_zero
  apply Nat.eq_of_factorization_eq hprod (pow_ne_zero _ hw)
  intro p
  by_cases hp : p.Prime
  · rw [mults_val, ← ha p hp]
    simp [Nat.factorization_pow]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Group the factors of the list by their indices and read off multiplicities. -/
theorem list_to_mults (_hc : Composite n d) (hr : Represents n d e xs) :
    ∃ s : Finset ℕ, (∀ u ∈ s, 2 ≤ u) ∧ ∃ a : ℕ → ℕ, ∀ p : ℕ, p.Prime →
      e * (W n d).factorization p = ∑ u ∈ s, a u * u.factorial.factorization p := by
  refine ⟨xs.toFinset, fun u hu => hr.2.1 u (List.mem_toFinset.mp hu),
    fun u => xs.count u, fun p _ => ?_⟩
  rw [← mults_val, ← prod_list_map_count xs Nat.factorial, hr.2.2]
  simp [Nat.factorization_pow]

end Hickerson
