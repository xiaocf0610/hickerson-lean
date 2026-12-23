module

public import Hickerson.AnalyticDefs
public import Hickerson.WindowSlot
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Accounting for prime multiplicities in an interval

For each prime, keep one vertex given by `slot`. All the other exponents
together cost at most 0.736 times the exponent in `(d-1)!`. If any of
these exponents is positive, the same allowance covers the kept vertex.
-/

noncomputable section
namespace Hickerson.Interval
open Finset

theorem weight_zero : E 0 = 0 := by simp [E, cost]

theorem weight_nonneg (a : ℕ) : 0 ≤ E a := by
  unfold E
  positivity

theorem weight_antitone {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : E b ≤ E a := by
  have step (k : ℕ) : cost (k+2) ≤ cost (k+1) := by
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals first | exact le_rfl | decide
  have le : cost b ≤ cost a := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hb ih =>
      obtain _ | b := b
      · omega
      exact (step b).trans ih
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr le) (by norm_num)

theorem weight_le_one (a : ℕ) : E a ≤ E 1 := by
  rcases a with _ | a
  · rw [weight_zero]
    exact weight_nonneg _
  exact weight_antitone (by decide) (by omega)

private theorem weight_le_linear (a : ℕ) : E a ≤ 0.736 * a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [weight_zero]
  have h : (1 : ℝ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha
  have h1 : E 1 = 0.736 := by norm_num [E, cost]
  linarith only [h, h1, weight_le_one a]

/-- Extending the sum to a common set of primes inserts only zeros. -/
theorem V_on {x : ℕ} {s : Finset ℕ} (hs : x.primeFactors ⊆ s) :
    V x = ∑ p ∈ s, E (x.factorization p) * Real.log (p : ℝ) := by
  refine sum_subset hs fun p _ hp => ?_
  have h : x.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  rw [h, weight_zero, zero_mul]

private theorem log_on {x : ℕ} {s : Finset ℕ} (hs : x.primeFactors ⊆ s) :
    Real.log (x : ℝ) = ∑ p ∈ s, (x.factorization p : ℝ) * Real.log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  refine sum_subset hs fun p _ hp => ?_
  have h : x.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  simp only [h, Nat.cast_zero, zero_mul]

/-- The fee of the distinguished vertex only needs to be counted
separately when the factorial exponent vanishes. -/
private theorem weight_sum {s : Finset ℕ} {i b t : ℕ} {a : ℕ → ℕ}
    (hi : i ∈ s) (hb : 0 < b) (hl : b ≤ ∑ j ∈ s, a j)
    (hu : ∑ j ∈ s, a j ≤ a i + t) :
    ∑ j ∈ s, E (a j) ≤ E b + 1.472 * (t : ℝ) := by
  rw [← add_sum_erase _ _ hi] at hl hu ⊢
  have hr : ∑ j ∈ s.erase i, a j ≤ t := Nat.le_of_add_le_add_left hu
  have hrest : ∑ j ∈ s.erase i, E (a j) ≤ 0.736 * (t : ℝ) := by
    calc
      _ ≤ ∑ j ∈ s.erase i, 0.736 * (a j : ℝ) :=
        sum_le_sum fun j _ => weight_le_linear (a j)
      _ = 0.736 * ((∑ j ∈ s.erase i, a j : ℕ) : ℝ) := by rw [Nat.cast_sum, mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (by norm_num)
  rcases eq_or_ne t 0 with rfl | ht
  · have he := Nat.eq_zero_of_le_zero hr
    rw [he, add_zero] at hl
    simpa using add_le_add (weight_antitone hb hl) hrest
  have h1 : E 1 = 0.736 := by norm_num [E, cost]
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
  linarith only [weight_le_one (a i), weight_nonneg b, h1, hrest, ht']

private theorem floor_le_val {p m : ℕ} (hp : p.Prime) :
    m / p ≤ m.factorial.factorization p := by
  have h := Nat.factorial_dvd_factorial (Nat.mul_div_le m p)
  have hv := (Nat.factorization_le_iff_dvd (p * (m / p)).factorial_ne_zero
    m.factorial_ne_zero).mpr h p
  rw [Nat.factorization_factorial_mul hp] at hv
  exact (Nat.le_add_left _ _).trans hv

/-- Sum of the vertex weights, including the repeated-prime fee. -/
theorem vertex_sum {n d P : ℕ} (hpos : 0 < d) (hn : d ≤ n)
    (hp : LargestPrime (W n d) P) (hd : P.factorial ∣ W n d) :
    ∑ i ∈ range d, V (n-i) ≤ F P + 1.472 * Real.log (d-1).factorial := by
  let s := (range (P+1)).filter Nat.Prime
  have hw := (W_pos hn).ne'
  have hs : (W n d).primeFactors ⊆ s := by
    intro p h
    obtain ⟨hpp, hdiv, _⟩ := Nat.mem_primeFactors.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hp.2.2 p hpp hdiv)), hpp⟩
  have hf : (d-1).factorial.primeFactors ⊆ s := by
    have hdiv : (d-1).factorial ∣ W n d :=
      (Nat.factorial_dvd_factorial (Nat.sub_le d 1)).trans (Nat.factorial_dvd_descFactorial n d)
    exact (Nat.primeFactors_mono hdiv hw).trans hs
  have hentry (i : ℕ) (hi : i ∈ range d) : (n-i).primeFactors ⊆ s := by
    have hdiv : n-i ∣ W n d := by
      rw [W_prod]
      exact dvd_prod_of_mem (fun j => n-j) hi
    exact (Nat.primeFactors_mono hdiv hw).trans hs
  rw [sum_congr rfl (fun i hi => V_on (hentry i hi)), sum_comm, log_on hf,
    F, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p h => ?_
  obtain ⟨hle, hpp⟩ := mem_filter.mp h
  have h₁ : 0 < P / p :=
    Nat.div_pos (Nat.le_of_lt_succ (mem_range.mp hle)) hpp.pos
  have h₂ := (floor_le_val hpp).trans
    ((Nat.factorization_le_iff_dvd P.factorial_ne_zero hw).mpr hd p)
  obtain ⟨i, hi, h₃⟩ := slot hpos hn hpp
  rw [W_val hn] at h₂ h₃
  rw [← sum_mul, ← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (weight_sum (mem_range.mpr hi) h₁ h₂ h₃)
    (Real.log_natCast_nonneg p)

end Hickerson.Interval
end
