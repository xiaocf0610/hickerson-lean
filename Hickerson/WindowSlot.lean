module

public import Hickerson.Defs
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! Valuations of a product of consecutive integers. -/
namespace Hickerson
open Finset

variable {n d p i a w : ℕ}

theorem W_pos (hn : d ≤ n) : 0 < W n d := Nat.descFactorial_pos.mpr hn

theorem W_prod (n d : ℕ) : W n d = ∏ i ∈ range d, (n-i) :=
  Nat.descFactorial_eq_prod_range n d

theorem W_val (hn : d ≤ n) (p : ℕ) :
    (W n d).factorization p = ∑ i ∈ range d, (n-i).factorization p := by
  rw [W_prod]
  exact Nat.factorization_prod_apply fun j hj => by
    have := mem_range.mp hj
    omega

private theorem factorization_dist {x y : ℕ} (hp : p.Prime) (hxy : x ≠ y)
    (h : x.factorization p ≤ y.factorization p) (hy : y ≠ 0) :
    x.factorization p ≤ (max x y - min x y).factorization p := by
  have h₁ : p ^ x.factorization p ∣ x := Nat.ordProj_dvd _ _
  have h₂ := (hp.pow_dvd_iff_le_factorization hy).mpr h
  rcases lt_or_gt_of_ne hxy with hxy | hxy
  · rw [max_eq_right hxy.le, min_eq_left hxy.le]
    exact (hp.pow_dvd_iff_le_factorization (by omega)).mp (Nat.dvd_sub h₂ h₁)
  · rw [max_eq_left hxy.le, min_eq_right hxy.le]
    exact (hp.pow_dvd_iff_le_factorization (by omega)).mp (Nat.dvd_sub h₁ h₂)

private theorem sum_le_factorial {f : ℕ → ℕ} {m : ℕ}
    (h : ∀ i < m, f i ≤ (i+1).factorization p) :
    ∑ i ∈ range m, f i ≤ m.factorial.factorization p := by
  rw [Nat.factorial_eq_prod_range_add_one, Nat.factorization_prod_apply (fun i _ => by omega)]
  exact sum_le_sum fun _ hi => h _ (mem_range.mp hi)

/-- Lemma 3.3. All entries except the one with maximal valuation can be
charged to their distances from that entry, on the two sides separately. -/
theorem slot (hd : 0 < d) (hn : d ≤ n) (hp : p.Prime) :
    ∃ i < d, (W n d).factorization p ≤ (n-i).factorization p + (d-1).factorial.factorization p := by
  let f := fun j : ℕ => (n-j).factorization p
  obtain ⟨i, hi, hi'⟩ := exists_max_image (range d) f ⟨0, mem_range.mpr hd⟩
  have hid := mem_range.mp hi
  have dist (j : ℕ) (hj : j < d) (hne : j ≠ i) :
      f j ≤ (max (n-j) (n-i) - min (n-j) (n-i)).factorization p :=
    factorization_dist hp (by omega) (hi' j (mem_range.mpr hj)) (by omega)
  have left : ∑ j ∈ range i, f j ≤ i.factorial.factorization p := by
    rw [← sum_range_reflect f]
    apply sum_le_factorial
    intro j hj
    have h := dist (i-1-j) (by omega) (by omega)
    rwa [show max (n-(i-1-j)) (n-i) - min (n-(i-1-j)) (n-i) = j+1 by omega] at h
  have right : ∑ j ∈ range (d-1-i), f (i+1+j) ≤ (d-1-i).factorial.factorization p := by
    apply sum_le_factorial
    intro j hj
    have h := dist (i+1+j) (by omega) (by omega)
    rwa [show max (n-(i+1+j)) (n-i) - min (n-(i+1+j)) (n-i) = j+1 by omega] at h
  have hfac := (Nat.factorization_le_iff_dvd
    (mul_ne_zero i.factorial_ne_zero (d-1-i).factorial_ne_zero)
    (d-1).factorial_ne_zero).mpr (Nat.factorial_mul_factorial_dvd_factorial (by omega)) p
  rw [Nat.factorization_mul i.factorial_ne_zero (d-1-i).factorial_ne_zero,
      Finsupp.add_apply] at hfac
  refine ⟨i, hid, ?_⟩
  rw [W_val hn]
  change ∑ j ∈ range d, f j ≤ f i + _
  conv_lhs => rw [show d = i+1+(d-1-i) by omega, sum_range_add, sum_range_succ]
  omega

/-- A lower bound on the valuation fixes a short interval of residues. -/
theorem residue (hd : 0 < d) (hn : d ≤ n) (hp : p.Prime)
    (ha : a ≤ (W n d).factorization p) :
    n % p^(a-(d-1).factorial.factorization p) < d := by
  obtain ⟨i, hi, hb⟩ := slot hd hn hp
  have h := (hp.pow_dvd_iff_le_factorization (show n-i ≠ 0 by omega)).mpr
    (show a-(d-1).factorial.factorization p ≤ (n-i).factorization p by omega)
  have he : n % p^(a-(d-1).factorial.factorization p) = i % p^(a-(d-1).factorial.factorization p) := by
    conv_lhs => rw [show n = (n-i)+i by omega, Nat.add_mod, Nat.mod_eq_zero_of_dvd h,
      zero_add, Nat.mod_mod]
  rw [he]
  exact lt_of_le_of_lt (Nat.mod_le _ _) hi

theorem binary_val_bound (hd : 0 < d) (hn : d ≤ n) (hw : n ≤ 2^w) :
    (W n d).factorization 2 ≤ w + (d-1) := by
  obtain ⟨i, _, hi⟩ := slot hd hn Nat.prime_two
  have h₂ := Nat.factorization_factorial_le_div_pred Nat.prime_two (d-1)
  have h₁ := Nat.factorization_le_of_le_pow (le_trans (Nat.sub_le n i) hw)
  omega

theorem binary_factorial_lower (hw : n < 2^w) :
    n ≤ n.factorial.factorization 2 + w := by
  have hlist (xs : List ℕ) (h : ∀ i ∈ xs, i < 2) : xs.sum ≤ xs.length := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      have hj := h j (by simp)
      have ht := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
      rw [List.sum_cons, List.length_cons]
      omega
  have hsum := (hlist (Nat.digits 2 n) (fun _ hi => Nat.digits_lt_base (by decide) hi)).trans
    ((Nat.digits_length_le_iff (by decide : 1 < 2) n).mpr hw)
  have h := Nat.sub_one_mul_factorization_factorial (n := n) Nat.prime_two
  omega

end Hickerson
