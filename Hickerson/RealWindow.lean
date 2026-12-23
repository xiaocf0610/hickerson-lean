module

public import Hickerson.Cone
public import Hickerson.Window

@[expose] public section

/-! Lemma 3.1 for a specified real solution of the valuation equations.
The largest positive index and the mass formula refer to the given coefficients. -/
namespace Hickerson
open Finset
variable {n d : ℕ}

/-- A prime occurs precisely when a positive coefficient reaches it. -/
theorem real_prime_dvd_iff (hc : Composite n d) (s : Finset ℕ)
    (a : ℕ → ℝ) (ha : ∀ u ∈ s, 0 ≤ a u)
    (hval : ∀ p : ℕ, p.Prime →
      ((W n d).factorization p : ℝ) = ∑ u ∈ s, a u * (u.factorial.factorization p : ℝ))
    {p : ℕ} (hp : p.Prime) :
    p ∣ W n d ↔ ∃ u ∈ s, 0 < a u ∧ p ≤ u := by
  have hw : p ∣ W n d ↔ 0 < ((W n d).factorization p : ℝ) := by
    rw [Nat.cast_pos]
    exact hp.dvd_iff_one_le_factorization (W_pos hc.2.1.le).ne'
  have hu (u : ℕ) : 0 < (u.factorial.factorization p : ℝ) ↔ p ≤ u := by
    rw [Nat.cast_pos, ← hp.dvd_factorial]
    exact (hp.dvd_iff_one_le_factorization u.factorial_ne_zero).symm
  rw [hw, hval p hp, sum_pos_iff_of_nonneg (fun u h => mul_nonneg (ha u h) (Nat.cast_nonneg _))]
  constructor
  · rintro ⟨u, h, hpos⟩
    exact ⟨u, h, pos_of_mul_pos_left hpos (Nat.cast_nonneg _),
      (hu u).mp (pos_of_mul_pos_right hpos (ha u h))⟩
  · rintro ⟨u, h, hpos, hle⟩
    exact ⟨u, h, mul_pos hpos ((hu u).mpr hle)⟩

/-- The prime provided by Bertrand at n/2 misses all interval entries. -/
private theorem missing_prime (hc : Composite n d) :
    ∃ q, Nat.Prime q ∧ q ≤ n-d ∧ ¬ q ∣ W n d := by
  obtain ⟨hd, hn, hc⟩ := hc
  obtain ⟨q, hq, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  have hq' : q ≤ n-d := le_of_not_gt (fun h => hc q h (by omega) hq)
  refine ⟨q, hq, hq', fun h => ?_⟩
  have hpos := hq.factorization_pos_of_dvd (W_pos hn.le).ne' h
  have hz : (W n d).factorization q = 0 := by
    rw [W_val hn.le]
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    apply Nat.factorization_eq_zero_of_not_dvd
    exact Nat.not_dvd_of_lt_of_lt_mul_succ (k := 1) (by omega) (by omega)
  exact hpos.ne' hz

/-- The upper tail has mass exactly the top prime valuation. A zero coefficient
may have an arbitrarily large index without contributing to the sum. -/
private theorem real_top_mass (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ u ∈ s, 0 ≤ a u)
    {P : ℕ} (hp : P.Prime) (hupper : ∀ u ∈ s, 0 < a u → u < 2*P) :
    (∑ u ∈ s with P ≤ u, a u) = ∑ u ∈ s, a u * (u.factorial.factorization P : ℝ) := by
  rw [sum_filter]
  refine sum_congr rfl fun u hu => ?_
  by_cases h : P ≤ u
  · rw [ite_eq_left h]
    rcases (ha u hu).eq_or_lt with hzero | hpos
    · rw [← hzero, zero_mul]
    · rw [factorial_top_prime hp h (hupper u hu hpos), Nat.cast_one, mul_one]
  · rw [ite_eq_right h, Nat.factorization_factorial_eq_zero_of_lt (lt_of_not_ge h),
      Nat.cast_zero, mul_zero]

/-- Lemma 3.1 and its mass identity, for the original coefficients of a real
solution. Each full unit of mass at indices at least P contributes a copy of P!. -/
theorem real_window (hc : Composite n d) (s : Finset ℕ) (hs : ∀ u ∈ s, 2 ≤ u)
    (a : ℕ → ℝ) (ha : ∀ u ∈ s, 0 ≤ a u)
    (hval : ∀ p : ℕ, p.Prime →
      ((W n d).factorization p : ℝ) = ∑ u ∈ s, a u * (u.factorial.factorization p : ℝ)) :
    ∃ P r : ℕ, r ∈ s ∧ 0 < a r ∧ (∀ u ∈ s, 0 < a u → u ≤ r) ∧
      2*d < n ∧ r < n-d+1 ∧ P ≤ r ∧ r < 2*P ∧ LargestPrime (W n d) P ∧
      P.factorial ∣ W n d ∧ (∑ u ∈ s with P ≤ u, a u) = ((W n d).factorization P : ℝ) ∧
      1 ≤ (W n d).factorization P ∧ (∀ p : ℕ, p.Prime → (p ∣ W n d ↔ p ≤ r)) ∧
      P.factorial ^ (W n d).factorization P ∣ W n d := by
  obtain ⟨P, hP⟩ := hc.exists_largestPrime
  have hw := (W_pos hc.2.1.le).ne'
  have hpos := hP.1.factorization_pos_of_dvd hw hP.2.1
  obtain ⟨u, hu, hau, _⟩ := (real_prime_dvd_iff hc s a ha hval hP.1).mp hP.2.1
  obtain ⟨r, hr, hmax⟩ := exists_max_image (s.filter fun v => 0 < a v) id
    ⟨u, mem_filter.mpr ⟨hu, hau⟩⟩
  obtain ⟨hrs, har⟩ := mem_filter.mp hr
  have hrmax (v : ℕ) (hv : v ∈ s) (hav : 0 < a v) : v ≤ r :=
    hmax v (mem_filter.mpr ⟨hv, hav⟩)
  have support (p : ℕ) (hp : p.Prime) : p ∣ W n d ↔ p ≤ r := by
    rw [real_prime_dvd_iff hc s a ha hval hp]
    exact ⟨fun ⟨v, hv, hav, h⟩ => h.trans (hrmax v hv hav), fun h => ⟨r, hrs, har, h⟩⟩
  obtain ⟨l, hl, hln, hlw⟩ := missing_prime hc
  have hgap : r < n-d := (lt_of_not_ge fun h => hlw ((support l hl).mpr h)).trans_le hln
  have hr₂ := hs r hrs
  obtain ⟨q, hq, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (r/2) (by omega)
  have hqP := hP.2.2 q hq ((support q hq).mpr (by omega))
  have hrP : r < 2*P := by omega
  have hmass : (∑ v ∈ s with P ≤ v, a v) = ((W n d).factorization P : ℝ) :=
    (real_top_mass s a ha hP.1 fun v hv hav => (hrmax v hv hav).trans_lt hrP).trans
      (hval P hP.1).symm
  have hdvd : P.factorial ^ (W n d).factorization P ∣ W n d := by
    apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ P.factorial_ne_zero) hw).mp
    intro p hp
    have hdom : ((W n d).factorization P : ℝ) * (P.factorial.factorization p : ℝ) ≤
        ((W n d).factorization p : ℝ) := by
      rw [← hmass, sum_filter, sum_mul, hval p hp]
      refine sum_le_sum fun v hv => ?_
      by_cases h : P ≤ v
      · rw [ite_eq_left h]
        apply mul_le_mul_of_nonneg_left _ (ha v hv)
        exact Nat.cast_le.mpr ((Nat.factorization_le_iff_dvd P.factorial_ne_zero
          v.factorial_ne_zero).mpr (Nat.factorial_dvd_factorial h) p)
      · rw [ite_eq_right h, zero_mul]
        exact mul_nonneg (ha v hv) (Nat.cast_nonneg _)
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact_mod_cast hdom
  exact ⟨P, r, hrs, har, hrmax, hc.gap, by omega, (support P hP.1).mp hP.2.1,
    hrP, hP, (dvd_pow (dvd_refl _) hpos.ne').trans hdvd, hmass, hpos, support, hdvd⟩

#print axioms Hickerson.real_window
end Hickerson
