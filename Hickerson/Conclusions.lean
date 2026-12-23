module

public import Hickerson.Defs
public import Hickerson.ConclusionTable
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# From the interval classification to the factorial identities

The only global input is `Classification`. The cancellation argument includes
the case where the list becomes empty. Repeated indices are allowed, and the
representatives used for counting are in weakly decreasing order.
-/

set_option autoImplicit false

namespace Hickerson

private theorem candidate_of_good {n d : ℕ} (hg : Good n d) : candidate (W n d) := by
  rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold candidate <;> decide

/-- Taking parameter zero in each row gives a representative at every exponent. -/
theorem good_represents {n d : ℕ} (hg : Good n d) :
    ∀ e : ℕ, 0 < e → ∃ xs, Represents n d e xs := by
  intro e he
  have ht : ∃ ys, table (W n d) e ys := by
    rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,.inl ⟨rfl,0,Nat.zero_le _,rfl⟩⟩
    · exact ⟨_,.inr (.inl ⟨rfl,0,Nat.zero_le _,rfl⟩)⟩
    · exact ⟨_,.inr (.inr ⟨rfl,rfl⟩)⟩
  obtain ⟨ys,hys⟩ := ht
  exact ⟨ys,he,fun _ hu => (table_bounds hys hu).1,table_value he hys⟩

/-- The complete list in Theorem 1.1, up to arbitrary permutation of the factors. -/
theorem all_powers_iff (h : Classification) {n d e : ℕ} {xs : List ℕ} (hc : Composite n d) :
    Represents n d e xs ↔ Good n d ∧ 0 < e ∧ ∃ ys, table (W n d) e ys ∧ xs.Perm ys := by
  constructor
  · intro hr
    have hg := h n d e xs hc hr
    exact ⟨hg,hr.1,(terminal_perm_iff (candidate_of_good hg) hr.1 hr.2.1).1 hr.2.2⟩
  · rintro ⟨_,he,ys,ht,hp⟩
    exact ⟨he,fun _ hu => (table_bounds ht (hp.subset hu)).1,
      (hp.map Nat.factorial).prod_eq.trans (table_value he ht)⟩

/-- Representations in Corollary 1.3. The head is the maximum by the pairwise
condition. For positive `e`, its count condition ensures the list is nonempty. -/
def Powers (e : ℕ) : Set (ℕ × List ℕ) :=
  {(n,xs) | n.factorial ^ e = value xs ∧ xs.Pairwise (· ≥ ·) ∧
    xs.headI < n - 1 ∧ (∀ a ∈ xs, 1 < a) ∧ e ≤ xs.count xs.headI}

private theorem prime_le_max {xs : List ℕ} {p b : ℕ} (hp : p.Prime)
    (hb : ∀ t ∈ xs, t ≤ b) (hd : p ∣ value xs) : p ≤ b := by
  induction xs with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons a xs ih =>
    rw [value_cons] at hd
    rcases hp.dvd_mul.mp hd with ha | ht
    · exact (hp.dvd_factorial.mp ha).trans (hb a List.mem_cons_self)
    · exact ih (fun u hu => hb u (List.mem_cons_of_mem _ hu)) ht

private theorem max_block {b e : ℕ} {xs : List ℕ} (hs : xs.Pairwise (· ≥ ·))
    (hb : ∀ u ∈ xs, u ≤ b) (hc : e ≤ xs.count b) :
    ∃ ys, xs = List.replicate e b ++ ys := by
  induction e generalizing xs with
  | zero => exact ⟨xs, rfl⟩
  | succ e ih =>
    cases xs with
    | nil => simp at hc
    | cons x xs =>
      obtain ⟨hx,hs'⟩ := List.pairwise_cons.mp hs
      have hx' : b ≤ x := by
        have hm := List.count_pos_iff.mp (Nat.zero_lt_of_lt hc)
        rcases List.mem_cons.mp hm with rfl | ht
        · exact le_rfl
        · exact hx b ht
      have hxb := Nat.le_antisymm (hb x List.mem_cons_self) hx'
      subst x
      simp at hc
      obtain ⟨ys,rfl⟩ := ih hs' hx hc
      exact ⟨ys,by rw [List.replicate_succ, List.cons_append]⟩

private theorem cancel_prefix {n b e : ℕ} (hb : b ≤ n) (ys : List ℕ) :
    n.factorial ^ e = value (List.replicate e b ++ ys) ↔
      value ys = W n (n - b) ^ e := by
  have hf : b.factorial * W n (n - b) = n.factorial := by
    have h := Nat.factorial_mul_descFactorial (Nat.sub_le n b)
    rwa [Nat.sub_sub_self hb] at h
  have hv : value (List.replicate e b ++ ys) = b.factorial ^ e * value ys := by
    simp [value, List.prod_replicate]
  rw [hv, ← hf, mul_pow, mul_right_inj' (pow_ne_zero _ (Nat.factorial_ne_zero _)), eq_comm]

private theorem head_block {b e : ℕ} (he : 0 < e) (ys : List ℕ) :
    (List.replicate e b ++ ys).headI = b := by
  cases e with
  | zero => omega
  | succ e => simp [List.replicate_succ]

private theorem forward (h : Classification) {n e : ℕ} {xs : List ℕ} (he : 0 < e)
    (hr : (n,xs) ∈ Powers e) :
    ∃ d ys, Good n d ∧ table (W n d) e ys ∧ xs = List.replicate e (n-d) ++ ys := by
  obtain ⟨hv,hs,hgap,hlo,hcnt⟩ := hr
  let b := xs.headI
  have hb : 2 ≤ b := hlo b (List.count_pos_iff.mp (he.trans_le hcnt))
  have hmax : ∀ u ∈ xs, u ≤ b := by
    intro u hu
    unfold b
    cases xs with
    | nil => simp at hu
    | cons x xs =>
      rcases List.mem_cons.mp hu with rfl | ht
      · exact le_rfl
      · exact (List.pairwise_cons.mp hs).1 u ht
  change b < n - 1 at hgap
  have hbn : b ≤ n := by omega
  have hc : Composite n (n-b) := by
    refine ⟨by omega,by omega,?_⟩
    intro p hp hpn hprime
    have hd : p ∣ n.factorial ^ e := dvd_pow (hprime.dvd_factorial.mpr hpn) he.ne'
    rw [hv] at hd
    have := prime_le_max hprime hmax hd
    omega
  obtain ⟨ys,hxy⟩ := max_block hs hmax hcnt
  rw [hxy] at hv hs hlo
  have hy : ∀ u ∈ ys, 2 ≤ u := fun u hu => hlo u (List.mem_append_right _ hu)
  have hy' := (cancel_prefix hbn ys).mp hv
  have hg := h n (n-b) e ys hc ⟨he,hy,hy'⟩
  have sorted := (List.pairwise_append.mp hs).2.1
  exact ⟨n-b,ys,hg,(terminal_sorted_iff (candidate_of_good hg) he hy sorted).1 hy',
    by rwa [Nat.sub_sub_self hbn]⟩

private theorem backward {n d e : ℕ} {ys : List ℕ} (he : 0 < e) (hg : Good n d)
    (ht : table (W n d) e ys) : (n,List.replicate e (n-d) ++ ys) ∈ Powers e := by
  have hb : 6 < n-d ∧ n-d < n-1 ∧ d ≤ n := by unfold Good at hg; omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply (cancel_prefix (Nat.sub_le n d) ys).mpr
    rw [Nat.sub_sub_self hb.2.2]
    exact table_value he ht
  · refine List.pairwise_append.mpr ⟨by simp,table_sorted ht,?_⟩
    intro a ha b hby
    have ha' := (List.mem_replicate.mp ha).2
    have hb' := (table_bounds ht hby).2
    omega
  · rw [head_block he]
    exact hb.2.1
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · have := (List.mem_replicate.mp ha).2
      omega
    · exact (table_bounds ht ha).1
  · rw [head_block he, List.count_append, List.count_replicate_self]
    exact Nat.le_add_right _ _

/-- A row of Table 1 after multiplying by the missing factorial power. -/
def row9 (e j : ℕ) := List.replicate e 7 ++ indices (e - 2*j) (2*e - j) j 0 0

def row10 (e j : ℕ) := List.replicate e 7 ++ indices 0 (e - j) 0 (e - j) j

def row16 (e : ℕ) := List.replicate e 14 ++ indices e 0 0 e 0

/-- Corollary 1.3, with all the sorted representatives given explicitly. -/
theorem powers_iff (h : Classification) {e n : ℕ} {xs : List ℕ} (he : 0 < e) :
    (n,xs) ∈ Powers e ↔
      (n = 9 ∧ ∃ j ≤ e / 2, xs = row9 e j) ∨
      (n = 10 ∧ ∃ j ≤ e, xs = row10 e j) ∨
      (n = 16 ∧ xs = row16 e) := by
  constructor
  · intro hr
    obtain ⟨d,ys,hg,ht,rfl⟩ := forward h he hr
    rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change table 72 e ys at ht
      simp [table] at ht
      obtain ⟨j,hj,rfl⟩ := ht
      exact .inl ⟨rfl,j,hj,rfl⟩
    · change table 720 e ys at ht
      simp [table] at ht
      obtain ⟨j,hj,rfl⟩ := ht
      exact .inr (.inl ⟨rfl,j,hj,rfl⟩)
    · change table 240 e ys at ht
      simp [table] at ht
      subst ys
      exact .inr (.inr ⟨rfl,rfl⟩)
  · rintro (⟨rfl,j,hj,rfl⟩ | ⟨rfl,j,hj,rfl⟩ | ⟨rfl,rfl⟩)
    · exact backward (d:=2) he (.inl ⟨rfl,rfl⟩) (.inl ⟨rfl,j,hj,rfl⟩)
    · exact backward (d:=3) he (.inr (.inl ⟨rfl,rfl⟩)) (.inr (.inl ⟨rfl,j,hj,rfl⟩))
    · exact backward (d:=2) he (.inr (.inr ⟨rfl,rfl⟩)) (.inr (.inr ⟨rfl,rfl⟩))

/-- The largest index occurs exactly e times, and these are its only possible values. -/
theorem repeated (h : Classification) {e n : ℕ} {xs : List ℕ} (he : 0 < e)
    (hr : (n,xs) ∈ Powers e) :
    xs.count xs.headI = e ∧
      ((n,xs.headI) = (9,7) ∨ (n,xs.headI) = (10,7) ∨ (n,xs.headI) = (16,14)) := by
  rcases (powers_iff h he).1 hr with ⟨rfl,j,_,rfl⟩ | ⟨rfl,j,_,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [row9,row10,row16,head_block he,indices,List.count_replicate]

theorem repeated_pairs (h : Classification) {e n b : ℕ} (he : 0 < e) :
    (∃ xs, (n,xs) ∈ Powers e ∧ xs.headI = b) ↔
      (n,b) = (9,7) ∨ (n,b) = (10,7) ∨ (n,b) = (16,14) := by
  constructor
  · rintro ⟨xs,hr,rfl⟩
    exact (repeated h he hr).2
  · simp only [Prod.mk.injEq]
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨row9 e 0,(powers_iff h he).2 (.inl ⟨rfl,0,Nat.zero_le _,rfl⟩),head_block he _⟩
    · exact ⟨row10 e 0,(powers_iff h he).2 (.inr (.inl ⟨rfl,0,Nat.zero_le _,rfl⟩)),
        head_block he _⟩
    · exact ⟨row16 e,(powers_iff h he).2 (.inr (.inr ⟨rfl,rfl⟩)),head_block he _⟩

/-- Indices of the parametrization, with a singleton for the unique last row. -/
abbrev Parameters (e : ℕ) := Fin (e / 2 + 1) ⊕ Fin (e + 1) ⊕ Unit

def enumerate (e : ℕ) : Parameters e → ℕ × List ℕ
  | .inl j => (9,row9 e j.val)
  | .inr (.inl j) => (10,row10 e j.val)
  | .inr (.inr _) => (16,row16 e)

theorem enumerate_injective (e : ℕ) : Function.Injective (enumerate e) := by
  rintro (i | i | _) (j | j | _) hr <;> simp [enumerate] at hr ⊢
  · have h := congrArg (List.count 4) hr
    simp [row9,indices,List.count_replicate] at h
    exact Fin.ext h
  · have h := congrArg (List.count 6) hr
    simp [row10,indices,List.count_replicate] at h
    exact Fin.ext h

theorem powers_eq_range (h : Classification) {e : ℕ} (he : 0 < e) :
    Powers e = Set.range (enumerate e) := by
  ext ⟨n,xs⟩
  rw [powers_iff h he]
  constructor
  · rintro (⟨rfl,j,hj,rfl⟩ | ⟨rfl,j,hj,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨.inl ⟨j,Nat.lt_succ_of_le hj⟩, rfl⟩
    · exact ⟨.inr (.inl ⟨j,Nat.lt_succ_of_le hj⟩),rfl⟩
    · exact ⟨.inr (.inr ()),rfl⟩
  · rintro ⟨(j|j|_),heq⟩ <;> simp only [enumerate,Prod.mk.injEq] at heq <;>
      obtain ⟨rfl,rfl⟩ := heq
    · exact .inl ⟨rfl,j.val,Nat.le_of_lt_succ j.isLt,rfl⟩
    · exact .inr (.inl ⟨rfl,j.val,Nat.le_of_lt_succ j.isLt,rfl⟩)
    · exact .inr (.inr ⟨rfl,rfl⟩)

theorem repeated_ncard (h : Classification) {e : ℕ} (he : 0 < e) :
    (Powers e).ncard = e / 2 + e + 3 := by
  rw [powers_eq_range h he, Set.ncard_range_of_injective (enumerate_injective e),
    Nat.card_eq_fintype_card]
  simp [Parameters]
  omega

/-!
## Exponent one

`S` uses the same sorted-list predicate as Erdős Problem 373 in Formal
Conjectures (file `ErdosProblems/373.lean`, revision `e688457d92e4`).
-/

/-- The solution set of Erdős Problem 373, including the head convention for []. -/
def S : Set (ℕ × List ℕ) :=
  {(n,xs) | n.factorial = (xs.map Nat.factorial).prod ∧ xs.Pairwise (· ≥ ·) ∧
    xs.headI < n - 1 ∧ ∀ a ∈ xs, 1 < a}

theorem S_eq_powers : S = Powers 1 := by
  ext ⟨n,xs⟩
  simp only [S,Powers,Set.mem_ofPred_eq,pow_one,value]
  constructor
  · rintro ⟨hv,hs,hgap,hlo⟩
    refine ⟨hv,hs,hgap,hlo,?_⟩
    cases xs with
    | nil =>
      change n.factorial = 1 at hv
      have := Nat.factorial_eq_one.mp hv
      omega
    | cons a xs => exact List.count_pos_iff.mpr List.mem_cons_self
  · rintro ⟨hv,hs,hgap,hlo,_⟩
    exact ⟨hv,hs,hgap,hlo⟩

/-- Corollary 1.2. The four exact solutions, with repetitions and order specified. -/
theorem hickerson (h : Classification) :
    S = {(9,[7,3,3,2]), (10,[7,6]), (10,[7,5,3]), (16,[14,5,2])} := by
  ext ⟨n,xs⟩
  rw [S_eq_powers, powers_iff h (by decide)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl,j,hj,rfl⟩ | ⟨rfl,j,hj,rfl⟩ | ⟨rfl,rfl⟩)
    · have : j = 0 := by omega
      subst j
      exact .inl ⟨rfl,rfl⟩
    · interval_cases j
      · exact .inr (.inr (.inl ⟨rfl,rfl⟩))
      · exact .inr (.inl ⟨rfl,rfl⟩)
    · exact .inr (.inr (.inr ⟨rfl,rfl⟩))
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact .inl ⟨rfl,0,by decide,rfl⟩
    · exact .inr (.inl ⟨rfl,1,by decide,rfl⟩)
    · exact .inr (.inl ⟨rfl,0,by decide,rfl⟩)
    · exact .inr (.inr ⟨rfl,rfl⟩)

theorem erdos_373 (h : Classification) : S.Finite := by
  rw [S_eq_powers, powers_eq_range h (by decide)]
  exact Set.finite_range _

theorem maximal_solution (h : Classification) :
    (16,[14,5,2]) ∈ S ∧ ∀ s ∈ S, s.fst ≤ 16 := by
  rw [hickerson h]
  simp

theorem suranyi (h : Classification) :
    {(n,a,b) : ℕ × ℕ × ℕ | n.factorial = a.factorial * b.factorial ∧
      1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n} = {(10,7,6)} := by
  ext ⟨n,a,b⟩
  simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨hv,_,ha,hb,hab,hgap⟩
    have hlt : a < n := by
      apply (Nat.factorial_lt (by omega : 0 < a)).mp
      rw [hv]
      exact lt_mul_of_one_lt_right (Nat.factorial_pos a) (Nat.one_lt_factorial.mpr hb)
    have hm : (n,[a,b]) ∈ S := by
      refine ⟨by simpa using hv,by simp [hab],by simpa using (show a < n-1 by omega),?_⟩
      simp [ha,hb]
    rw [hickerson h] at hm
    simpa using hm
  · rintro ⟨rfl,rfl,rfl⟩
    decide

#print axioms good_represents
#print axioms all_powers_iff
#print axioms repeated
#print axioms repeated_pairs
#print axioms repeated_ncard
#print axioms hickerson
#print axioms erdos_373
#print axioms maximal_solution
#print axioms suranyi

end Hickerson
