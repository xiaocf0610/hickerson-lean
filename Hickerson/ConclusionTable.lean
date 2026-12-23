module

public import Hickerson.Terminal

@[expose] public section

/-!
# Table 1 as lists

The count conditions in `terminal_iff` specify a unique list in decreasing order
for every admissible parameter. The permutation form below also applies to
unsorted inputs.
-/

set_option autoImplicit false

namespace Hickerson

/-- The indices of a factorial product supported on 2 through 6, in decreasing order. -/
def indices (a b c d f : ℕ) : List ℕ :=
  List.replicate f 6 ++ List.replicate d 5 ++ List.replicate c 4 ++
    List.replicate b 3 ++ List.replicate a 2

theorem indices_bounds {a b c d f t : ℕ} (ht : t ∈ indices a b c d f) :
    2 ≤ t ∧ t ≤ 6 := by
  simp only [indices, List.mem_append, List.mem_replicate] at ht
  omega

theorem indices_sorted (a b c d f : ℕ) : (indices a b c d f).Pairwise (· ≥ ·) := by
  simp [indices, List.pairwise_append, List.mem_replicate]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> intros <;> omega

private theorem perm_indices {xs : List ℕ} (lo : ∀ u ∈ xs, 2 ≤ u)
    (hi : ∀ u ∈ xs, u ≤ 10) (h₇ : xs.count 7 = 0) (h₈ : xs.count 8 = 0)
    (h₉ : xs.count 9 = 0) (h₁₀ : xs.count 10 = 0) :
    xs.Perm (indices (xs.count 2) (xs.count 3) (xs.count 4) (xs.count 5) (xs.count 6)) := by
  apply List.perm_iff_count.mpr
  intro u
  by_cases hu : 2 ≤ u ∧ u ≤ 10
  · obtain ⟨h₂,h₁⟩ := hu
    interval_cases u <;> simp [indices, List.count_replicate, h₇, h₈, h₉, h₁₀]
  · rw [List.count_eq_zero_of_not_mem (fun h => hu ⟨lo u h, hi u h⟩), eq_comm]
    exact List.count_eq_zero_of_not_mem fun h =>
      hu ⟨(indices_bounds h).1, (indices_bounds h).2.trans (by decide)⟩

/-- The three rows of Table 1. The list is a canonical representative of the multiset. -/
def table (w e : ℕ) (ys : List ℕ) : Prop :=
  (w = 72 ∧ ∃ j ≤ e / 2, ys = indices (e - 2*j) (2*e - j) j 0 0) ∨
  (w = 720 ∧ ∃ j ≤ e, ys = indices 0 (e - j) 0 (e - j) j) ∨
  (w = 240 ∧ ys = indices e 0 0 e 0)

theorem table_sorted {w e : ℕ} {ys : List ℕ} (ht : table w e ys) :
    ys.Pairwise (· ≥ ·) := by
  rcases ht with ⟨_,j,_,rfl⟩ | ⟨_,j,_,rfl⟩ | ⟨_,rfl⟩ <;> apply indices_sorted

theorem table_bounds {w e u : ℕ} {ys : List ℕ} (ht : table w e ys) (hu : u ∈ ys) :
    2 ≤ u ∧ u ≤ 6 := by
  rcases ht with ⟨_,j,_,rfl⟩ | ⟨_,j,_,rfl⟩ | ⟨_,rfl⟩ <;> exact indices_bounds hu

theorem table_value {w e : ℕ} {ys : List ℕ} (he : 0 < e) (ht : table w e ys) :
    value ys = w ^ e := by
  have hw : candidate w := by
    rcases ht with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> unfold candidate <;> decide
  apply (terminal_iff hw he (fun _ hu => (table_bounds ht hu).1)).2
  refine ⟨fun _ hu => (table_bounds ht hu).2.trans (by decide), ?_⟩
  rcases ht with ⟨rfl,j,hj,rfl⟩ | ⟨rfl,j,hj,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [listed, indices, List.count_replicate] <;> omega

theorem terminal_perm_iff {w e : ℕ} {xs : List ℕ} (hw : candidate w) (he : 0 < e)
    (lo : ∀ u ∈ xs, 2 ≤ u) :
    value xs = w ^ e ↔ ∃ ys, table w e ys ∧ xs.Perm ys := by
  constructor
  · intro hv
    obtain ⟨hi,h₇,h₈,h₉,h₁₀,h⟩ := (terminal_iff hw he lo).1 hv
    refine ⟨_,?_,perm_indices lo hi h₇ h₈ h₉ h₁₀⟩
    rcases h with ⟨h,hj,ha,hb,hd,hf⟩ | ⟨h,hj,ha,hb,hc,hd⟩ | ⟨h,ha,hb,hc,hd,hf⟩
    · exact .inl ⟨h,xs.count 4,by omega,by rw [ha,hb,hd,hf]⟩
    · exact .inr (.inl ⟨h,xs.count 6,hj,by rw [ha,hb,hc,hd]⟩)
    · exact .inr (.inr ⟨h,by rw [ha,hb,hc,hd,hf]⟩)
  · rintro ⟨ys,ht,hp⟩
    exact (hp.map Nat.factorial).prod_eq.trans (table_value he ht)

theorem terminal_sorted_iff {w e : ℕ} {xs : List ℕ} (hw : candidate w) (he : 0 < e)
    (lo : ∀ u ∈ xs, 2 ≤ u) (hs : xs.Pairwise (· ≥ ·)) :
    value xs = w ^ e ↔ table w e xs := by
  refine ⟨fun hv => ?_, table_value he⟩
  obtain ⟨ys,ht,hp⟩ := (terminal_perm_iff hw he lo).1 hv
  have hxy := hp.eq_of_pairwise (fun _ _ _ _ h k => Nat.le_antisymm k h) hs (table_sorted ht)
  exact hxy.symm ▸ ht

end Hickerson
