module

public import Hickerson.WeightsLog
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

/-!
## A majorant from seven factorials

The coefficients below give a majorant for the cost of p in F. Their
linear combination of floor functions has slope 82/35. After applying
Legendre's formula the same majorant applies to all prime powers,
since the extra terms are nonnegative.
-/

namespace Hickerson.Weights
open Real Finset

set_option maxHeartbeats 800000 in
private theorem majorant (k : ℕ) :
    cost k + 1000 * (k/2) + 668 * (k/3) + 164 * (k/5) + 328 * (k/7) ≤
    736 * k + 52 * (k/4) + 334 * (k/6) := by
  by_cases hk : k < 200
  · exact (show ∀ k < 200, cost k + 1000 * (k/2) + 668 * (k/3) + 164 * (k/5) + 328 * (k/7) ≤
        736 * k + 52 * (k/4) + 334 * (k/6) by decide +kernel) k hk
  have hc : cost k = 138 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ k by omega)
    rw [add_comm]
    rfl
  rw [hc]
  have h4 := Nat.succ_le_of_lt (Nat.lt_mul_div_succ k (by decide : 0 < 4))
  have h6 := Nat.succ_le_of_lt (Nat.lt_mul_div_succ k (by decide : 0 < 6))
  have hk200 : 200 ≤ k := le_of_not_gt hk
  linarith only [h4, h6, hk200, Nat.div_mul_le_self k 2, Nat.div_mul_le_self k 3,
    Nat.div_mul_le_self k 5, Nat.div_mul_le_self k 7]

private theorem majorant_val (m : ℕ) {p : ℕ} (hp : p.Prime) :
    cost (m/p) + 1000 * (m/2).factorial.factorization p + 668 * (m/3).factorial.factorization p +
      164 * (m/5).factorial.factorization p + 328 * (m/7).factorial.factorization p ≤
    736 * m.factorial.factorization p + 52 * (m/4).factorial.factorization p +
      334 * (m/6).factorial.factorization p := by
  let b := Nat.log p m + 2
  have hv (d : ℕ) : (m/d).factorial.factorization p =
      ∑ i ∈ Ico 1 b, m / p^i / d := by
    rw [Nat.factorization_factorial hp
      (show Nat.log p (m/d) < b from (Nat.log_mono_right (Nat.div_le_self m d)).trans_lt
        (by unfold b; omega))]
    apply sum_congr rfl
    intro i _
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d]
  have hc : cost (m/p) ≤ ∑ i ∈ Ico 1 b, cost (m / p^i) := by
    simpa using single_le_sum (f := fun i => cost (m / p^i)) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 b by rw [mem_Ico]; unfold b; omega)
  rw [hv, hv, hv, hv, hv, hv, Nat.factorization_factorial hp (show Nat.log p m < b by
    unfold b; omega)]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right hc _) _) _) _) ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_le_sum fun i _ => majorant _

private theorem L_sum {n m : ℕ} (h : n ≤ m) :
    L n = ∑ p ∈ (range (m+1)).filter Nat.Prime, (n.factorial.factorization p : ℝ) * log p := by
  have hprod := Nat.prod_primeFactors_pow_factorization n.factorial_ne_zero
  unfold L
  conv_lhs => rw [hprod, Nat.cast_prod]
  rw [Real.log_prod (by
    intro p hp
    exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  simp only [Nat.cast_pow, Real.log_pow]
  apply sum_subset
  · intro p hp
    obtain ⟨hp,hpn,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((hp.dvd_factorial.mp hpn).trans h)),hp⟩
  · intro p hpm hpn
    have hp := (mem_filter.mp hpm).2
    have hlt : n < p := lt_of_not_ge (fun hle =>
      hpn (Nat.mem_primeFactors.mpr ⟨hp,hp.dvd_factorial.mpr hle,n.factorial_ne_zero⟩))
    simp [Nat.factorization_factorial_eq_zero_of_lt hlt]

theorem factorial_majorant (m : ℕ) :
    1000 * F m + 1000 * L (m/2) + 668 * L (m/3) + 164 * L (m/5) + 328 * L (m/7) ≤
    736 * L m + 52 * L (m/4) + 334 * L (m/6) := by
  rw [L_sum (Nat.div_le_self m 2), L_sum (Nat.div_le_self m 3), L_sum (Nat.div_le_self m 5),
    L_sum (Nat.div_le_self m 7), L_sum (Nat.div_le_self m 4), L_sum (Nat.div_le_self m 6),
    L_sum (le_refl m), F]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro p hpm
  have hp := (mem_filter.mp hpm).2
  have h : (cost (m/p) : ℝ) + 1000 * (m/2).factorial.factorization p +
      668 * (m/3).factorial.factorization p + 164 * (m/5).factorial.factorization p +
      328 * (m/7).factorial.factorization p ≤
      736 * (m.factorial.factorization p : ℝ) + 52 * (m/4).factorial.factorization p +
      334 * (m/6).factorial.factorization p := by exact_mod_cast majorant_val m hp
  unfold E
  linarith only [mul_le_mul_of_nonneg_right h (log_nonneg (show (1 : ℝ) ≤ p by
    exact_mod_cast hp.pos))]

end Hickerson.Weights


