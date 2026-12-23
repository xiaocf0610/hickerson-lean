module

public import Hickerson.WindowSlot
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-! Prime support for a power of a product of consecutive composite integers. -/
namespace Hickerson
open Finset

variable {n d e p P r u w : ℕ} {xs : List ℕ}

/-- Data of the largest factorial index and the largest prime of an interval. -/
structure Window (n d : ℕ) (xs : List ℕ) (P r : ℕ) : Prop where
  rmem : r ∈ xs
  rmax : ∀ u ∈ xs, u ≤ r
  prime : LargestPrime (W n d) P
  support : ∀ p : ℕ, p.Prime → (p ∣ W n d ↔ p ≤ r)
  gap : r < n-d
  bounds : P ≤ r ∧ r < 2*P
  dvd : P.factorial ∣ W n d

private theorem half_prime (hn : 2 ≤ n) :
    ∃ l, Nat.Prime l ∧ n < 2*l ∧ l ≤ n := by
  obtain ⟨l, hl, h₁, h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  exact ⟨l, hl, by omega, by omega⟩

/-- A prime just above half of the endpoint lies before the interval. -/
private theorem Composite.before (hc : Composite n d) :
    ∃ l, Nat.Prime l ∧ n < 2*l ∧ l ≤ n-d := by
  obtain ⟨hd, hn, hc⟩ := hc
  obtain ⟨l, hl, h₁, h₂⟩ := half_prime (n := n) (by omega)
  exact ⟨l, hl, h₁, le_of_not_gt fun h => hc l h h₂ hl⟩

theorem Composite.gap (hc : Composite n d) : 2*d < n := by
  obtain ⟨l, _, h₁, h₂⟩ := hc.before
  have := hc.2.1
  omega

theorem Composite.W_gt_one (hc : Composite n d) : 1 < W n d := by
  obtain ⟨hd, hn, _⟩ := hc
  have hdvd : n ∣ W n d := by
    rw [W_prod]
    simpa using (dvd_prod_of_mem (f := fun i : ℕ => n-i)
      (mem_range.mpr (show 0 < d by omega)))
  exact lt_of_lt_of_le (by omega : 1 < n) (Nat.le_of_dvd (W_pos hn.le) hdvd)

theorem Composite.exists_largestPrime (hc : Composite n d) :
    ∃ P, LargestPrime (W n d) P := by
  have hne := Nat.nonempty_primeFactors.mpr hc.W_gt_one
  obtain ⟨P, hP, hmax⟩ := exists_max_image _ id hne
  exact ⟨P, Nat.prime_of_mem_primeFactors hP, Nat.dvd_of_mem_primeFactors hP,
    fun p hp h => hmax p (hp.mem_primeFactors h (W_pos hc.2.1.le).ne')⟩

/-- Legendre's formula has just one nonzero term in this range. -/
theorem factorial_top_prime (hp : p.Prime) (hp' : p ≤ u) (hu : u < 2*p) :
    u.factorial.factorization p = 1 := by
  have hsq : u < p^2 := by
    rw [sq]
    exact hu.trans_le (Nat.mul_le_mul_right p hp.two_le)
  have hlog := (Nat.log_lt_iff_lt_pow hp.one_lt (lt_of_lt_of_le hp.pos hp').ne').mpr hsq
  rw [Nat.factorization_factorial hp hlog, show Ico 1 2 = ({1} : Finset ℕ) by decide, sum_singleton, pow_one]
  have h₁ := (Nat.le_div_iff_mul_le hp.pos).mpr (show 1 * p ≤ u by simpa using hp')
  have h₂ := (Nat.div_lt_iff_lt_mul hp.pos).mpr hu
  omega

private theorem Composite.missing (hc : Composite n d) :
    ∃ l, Nat.Prime l ∧ l ≤ n-d ∧ ¬ l ∣ W n d := by
  obtain ⟨l, hl, h₁, h₂⟩ := hc.before
  refine ⟨l, hl, h₂, ?_⟩
  have hn := hc.2.1.le
  have h : (n-d).factorial * W n d = n.factorial := Nat.factorial_mul_descFactorial hn
  have hv := congrArg (fun a : ℕ => a.factorization l) h
  rw [Nat.factorization_mul (n-d).factorial_ne_zero (W_pos hn).ne', Finsupp.add_apply,
    factorial_top_prime hl h₂ (by omega), factorial_top_prime hl (by omega) h₁] at hv
  intro hdiv
  have := hl.factorization_pos_of_dvd (W_pos hn).ne' hdiv
  omega

theorem factorial_product_dvd_iff (hp : p.Prime) :
    p ∣ (xs.map Nat.factorial).prod ↔ ∃ u ∈ xs, p ≤ u := by
  induction xs with
  | nil => simp [hp.not_dvd_one]
  | cons u xs ih =>
    simp [hp.dvd_mul, hp.dvd_factorial, ih]

theorem Represents.prime_dvd_iff (hr : Represents n d e xs) (hp : p.Prime) :
    p ∣ W n d ↔ ∃ u ∈ xs, p ≤ u := by
  rw [← factorial_product_dvd_iff hp, hr.2.2]
  exact ⟨fun h => dvd_pow h hr.1.ne', hp.dvd_of_dvd_pow⟩

theorem factorial_product_ne_zero (xs : List ℕ) :
    (xs.map Nat.factorial).prod ≠ 0 := by
  induction xs with
  | nil => simp
  | cons u xs ih => exact mul_ne_zero u.factorial_ne_zero ih

theorem factorial_product_val (xs : List ℕ) (p : ℕ) :
    (xs.map Nat.factorial).prod.factorization p =
      (xs.map (fun u => u.factorial.factorization p)).sum := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ← ih,
      Nat.factorization_mul u.factorial_ne_zero (factorial_product_ne_zero xs),
      Finsupp.add_apply]

/-- Valuation form of the representation, with the common denominator retained. -/
theorem Represents.val_eq (hr : Represents n d e xs) (p : ℕ) :
    e * (W n d).factorization p = (xs.map (fun u => u.factorial.factorization p)).sum := by
  rw [← factorial_product_val, hr.2.2]
  simp [Nat.factorization_pow]

/-- The number of indices at least P is e times the valuation of P in W. -/
theorem top_mass (hr : Represents n d e xs) (hp : P.Prime)
    (hxs : ∀ u ∈ xs, u < 2*P) :
    (xs.filter (fun u => decide (P ≤ u))).length = e * (W n d).factorization P := by
  rw [hr.val_eq]
  clear hr
  induction xs with
  | nil => simp
  | cons u xs ih =>
    have ht := ih fun v hv => hxs v (List.mem_cons_of_mem _ hv)
    by_cases h : P ≤ u
    · simp [h, factorial_top_prime hp h (hxs u (by simp)), ht, add_comm]
    · simp [h, Nat.factorization_factorial_eq_zero_of_lt (lt_of_not_ge h), ht]

private theorem tail_val (P p : ℕ) (xs : List ℕ) :
    (xs.filter (fun u => decide (P ≤ u))).length * P.factorial.factorization p ≤
      (xs.map (fun u => u.factorial.factorization p)).sum := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    by_cases h : P ≤ u
    · have hle := (Nat.factorization_le_iff_dvd P.factorial_ne_zero
        u.factorial_ne_zero).mpr (Nat.factorial_dvd_factorial h) p
      simp only [List.filter_cons, h, decide_true, ite_true, List.length_cons,
        Nat.succ_mul, List.map_cons, List.sum_cons]
      omega
    · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ite_false,
        List.map_cons, List.sum_cons]
      omega

/-- In fact the full P-adic multiplicity of W can be extracted in blocks of P!. -/
theorem top_factorial_pow_dvd (hn : d ≤ n) (hr : Represents n d e xs) (hp : P.Prime)
    (hxs : ∀ u ∈ xs, u < 2*P) :
    P.factorial ^ (W n d).factorization P ∣ W n d := by
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ P.factorial_ne_zero) (W_pos hn).ne').mp
  intro p
  have h := tail_val P p xs
  rw [top_mass hr hp hxs, ← hr.val_eq, Nat.mul_assoc] at h
  simpa [Nat.factorization_pow] using Nat.le_of_mul_le_mul_left h hr.1

/-- Lemma 3.1 for all positive powers. -/
theorem window (hc : Composite n d) (hr : Represents n d e xs) :
    ∃ P r, Window n d xs P r := by
  obtain ⟨P, hP⟩ := hc.exists_largestPrime
  obtain ⟨u, hu, _⟩ := (hr.prime_dvd_iff hP.1).mp hP.2.1
  obtain ⟨r, hrm, hmax⟩ := exists_max_image xs.toFinset id ⟨u, List.mem_toFinset.mpr hu⟩
  have hrmem := List.mem_toFinset.mp hrm
  have hrmax : ∀ v ∈ xs, v ≤ r := fun v hv => hmax v (List.mem_toFinset.mpr hv)
  have support (p : ℕ) (hp : p.Prime) : p ∣ W n d ↔ p ≤ r := by
    rw [hr.prime_dvd_iff hp]
    exact ⟨fun ⟨v, hv, h⟩ => h.trans (hrmax v hv), fun h => ⟨r, hrmem, h⟩⟩
  obtain ⟨l, hl, hln, hlw⟩ := hc.missing
  have hgap : r < n-d := (lt_of_not_ge fun h => hlw ((support l hl).mpr h)).trans_le hln
  obtain ⟨q, hq, hrq, hqr⟩ := half_prime (hr.2.1 r hrmem)
  have hqP := hP.2.2 q hq ((support q hq).mpr hqr)
  have hrP : r < 2*P := by omega
  refine ⟨P, r, hrmem, hrmax, hP, support, hgap, ⟨(support P hP.1).mp hP.2.1, hrP⟩, ?_⟩
  have hpos := hP.1.factorization_pos_of_dvd (W_pos hc.2.1.le).ne' hP.2.1
  exact (dvd_pow (dvd_refl _) hpos.ne').trans
    (top_factorial_pow_dvd hc.2.1.le hr hP.1 fun v hv => (hrmax v hv).trans_lt hrP)

theorem Window.cap (h : Window n d xs P r) (hc : Composite n d) (hw : n ≤ 2^w) :
    P ≤ d+2*w+2 := by
  have hd := hc.1
  have hn := hc.2.1
  have hP := h.bounds.1
  have hr := h.gap
  have h₁ := binary_factorial_lower (show P < 2^w by omega)
  have h₂ := (Nat.factorization_le_iff_dvd P.factorial_ne_zero (W_pos hn.le).ne').mpr h.dvd 2
  have h₃ := binary_val_bound (by omega : 0 < d) hn.le hw
  omega

end Hickerson
