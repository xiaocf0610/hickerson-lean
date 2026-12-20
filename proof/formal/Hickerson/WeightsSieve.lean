import Hickerson.WeightsData
import Hickerson.WeightsLog
import Mathlib.Data.Nat.Prime.Factorial

/-!
## A prefix product for the finite range

Primality testing is unnecessary. The sieve retains every prime and
any additional survivors only enlarge the upper bound. We take the
binary logarithm of the entire product, losing at most one bit per
endpoint. The two levels of products keep the kernel stack shallow.
-/

namespace Hickerson.Weights
open Real Finset
noncomputable section

private theorem acc_succ (f : ℕ → ℕ) (a k : ℕ) :
    acc f a (k+1) = acc f a k * f (a+k+1) := rfl

def S (n : ℕ) := ∑ p ∈ range (n+1), log (sieve p : ℝ)

theorem sieve_prime {p : ℕ} (hp : p.Prime) : sieve p = p := by
  have h (n : ℕ) (hn : n < p) : p.gcd n.factorial = 1 :=
    hp.coprime_iff_not_dvd.mpr (fun hd => (Nat.not_le.mpr hn) (hp.dvd_factorial.mp hd))
  simp only [sieve, cond_eq_ite, Nat.beq_eq, Nat.ble_eq]
  rw [ite_eq_left]
  split_ifs
  · exact Nat.gcd_one_right _
  · exact h 3 (by omega)
  · exact h 14 (by omega)
  · rw [show modulus = Nat.factorial 200 by decide +kernel]
    exact h 200 (by omega)

private theorem sieve_pos {p : ℕ} (hp : 0 < p) : 0 < sieve p := by
  simp only [sieve, cond_eq_ite, Nat.beq_eq, Nat.ble_eq]
  split_ifs <;> omega

theorem sieve_log_nonneg (p : ℕ) : 0 ≤ log (sieve p : ℝ) := by
  by_cases hp : p = 0
  · simp [hp, show sieve 0 = 0 by decide]
  · exact log_nonneg (by exact_mod_cast sieve_pos (Nat.pos_of_ne_zero hp))

private theorem acc_spec (a k : ℕ) :
    0 < acc sieve a k ∧ log (acc sieve a k : ℝ) = S (a+k) - S a := by
  induction k with
  | zero => simp [acc]
  | succ k ih =>
    have h := sieve_pos (Nat.succ_pos (a+k))
    rw [acc_succ]
    refine ⟨Nat.mul_pos ih.1 h, ?_⟩
    rw [Nat.cast_mul, log_mul (by exact_mod_cast ih.1.ne') (by exact_mod_cast h.ne'),
      ih.2, Nat.add_succ a k]
    unfold S
    rw [sum_range_succ _ (a+k+1)]
    ring

private theorem segment_spec (k : ℕ) :
    0 < acc saved 0 k ∧ log (acc saved 0 k : ℝ) = S (200*k) := by
  induction k with
  | zero => simp [acc, S, show sieve 0 = 0 by decide]
  | succ k ih =>
    have h := acc_spec (200*k) 200
    rw [acc_succ, zero_add, saved_eq, segment, Nat.add_sub_cancel]
    refine ⟨Nat.mul_pos ih.1 h.1, ?_⟩
    rw [Nat.cast_mul, log_mul (by exact_mod_cast ih.1.ne') (by exact_mod_cast h.1.ne'),
      ih.2, h.2, Nat.mul_succ]
    ring

theorem bits_bounds (n : ℕ) :
    bits n * log 2 ≤ S n ∧ S n ≤ (bits n + 1 : ℝ) * log 2 := by
  have h := segment_spec (n/200)
  have g := acc_spec (200*(n/200)) (n%200)
  have he : log (prefixProd n : ℝ) = S n := by
    rw [prefixProd, Nat.cast_mul, log_mul (by exact_mod_cast h.1.ne')
      (by exact_mod_cast g.1.ne'), h.2, g.2, Nat.div_add_mod]
    ring
  rw [← he, bits, ilog_eq]
  exact log_bounds (Nat.mul_pos h.1 g.1)

end
end Hickerson.Weights

