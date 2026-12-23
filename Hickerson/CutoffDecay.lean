module

public import Hickerson.WindowBinary
public import Hickerson.Length

@[expose] public section

/-! # A stronger estimate for single factorials in the bounded range -/

namespace Hickerson
open Real

/-- Upper bound from a tangent to the logarithm, without integration. -/
theorem log_factorial_tangent {u : ℕ} (hu : 1 ≤ u) :
    log u.factorial ≤ ((u:ℝ)+1) * log u - u + 1 := by
  induction u, hu using Nat.le_induction with
  | base => simp
  | succ u hu ih =>
    have hp : (0:ℝ) < u := by exact_mod_cast hu
    have hq : (0:ℝ) < u+1 := by positivity
    have hf : (0:ℝ) < u.factorial := by exact_mod_cast Nat.factorial_pos _
    have h := log_le_sub_one_of_pos (div_pos hp hq)
    rw [log_div hp.ne' hq.ne'] at h
    have ht := mul_le_mul_of_nonneg_left h hq.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hq.ne'] at ht
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul hq.ne' hf.ne']
    linarith only [ht, ih]

private theorem bit_margin {k : ℕ} (hk : 8 ≤ k) :
    70*(k*(k+2)+k+1)+104 ≤ 26*2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith only [ih, hk]

/-- At bit budgets of at least eight, a factorial index may exceed
twice the dyadic base by four percent. This saves a whole bit near the
top of the certificate. -/
theorem binary_factorial_bits {k u : ℕ} (hk : 8 ≤ k) (hu : 25*u ≤ 52*2^k) :
    u.factorial ≤ (2^k)^u.factorial.factorization 2 := by
  have hk' : 32 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ k)
  by_cases hsmall : u ≤ 2^k
  · exact (binary_factorial u).trans (Nat.pow_le_pow_left (max_le hk' hsmall) _)
  have hu' : 1 ≤ u := by omega
  have hu'' : u < 2^(k+2) := by rw [pow_add]; omega
  have hmargin : 70*(k*(k+2)+k+1)+104 ≤ 26*u :=
    (bit_margin hk).trans (Nat.mul_le_mul_left 26 (by omega))
  have hmargin' : 70*((k:ℝ)*(k+2)+k+1)+104 ≤ 26*u := by exact_mod_cast hmargin
  have hbits : (u:ℝ) ≤ ↑(u.factorial.factorization 2) + (k+2:ℝ) := by
    exact_mod_cast binary_factorial_lower hu''
  have hup : (0:ℝ) < u := by exact_mod_cast hu'
  have hlog : log u ≤ ((k:ℝ)+1)*log 2 + 0.04 := by
    have hu₁ : 25*(u:ℝ) ≤ 52*2^k := by exact_mod_cast hu
    have hm : (u:ℝ) ≤ (26/25)*2^(k+1) := by rw [pow_succ]; linarith only [hu₁]
    have h := log_le_log hup hm
    rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_succ] at h
    linarith only [h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 26/25)]
  have lower := mul_le_mul_of_nonneg_right hbits
    (show (0:ℝ) ≤ k * log 2 by positivity)
  have upper := mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ u+1 by positivity)
  have slack := mul_le_mul_of_nonneg_left
    (show log 2 ≤ 0.7 by linarith only [log_two_lt_d9])
    (show (0:ℝ) ≤ u+k+1+k*(k+2) by positivity)
  have hgoal : log u.factorial ≤ log (((2:ℝ)^k)^u.factorial.factorization 2) := by
    rw [log_pow, log_pow]
    linarith only [lower, upper, slack, log_factorial_tangent hu', hmargin']
  have hf : (0:ℝ) < u.factorial := by exact_mod_cast Nat.factorial_pos _
  exact_mod_cast (log_le_log_iff hf (by positivity)).mp hgoal

/- Small bit budgets are faster to check with exact powers. The two
thresholds 61 and 131 and the final endpoint 263 are primes. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem small_bits : ∀ i : Fin 263,
    let u := i.val
    let k := if u < 61 then 5 else if u < 131 then 6 else 7
    u.factorial ≤ (2^k)^(u - (Nat.digits 2 u).sum) := by decide +kernel

theorem binary_factorial_small {u k : ℕ} (hu : u < 263)
    (hk : (if u < 61 then 5 else if u < 131 then 6 else 7) ≤ k) :
    u.factorial ≤ (2^k)^u.factorial.factorization 2 := by
  have h := Nat.sub_one_mul_factorization_factorial (n := u) Nat.prime_two
  rw [show u.factorial.factorization 2 = u - (Nat.digits 2 u).sum by omega]
  exact (small_bits ⟨u, hu⟩).trans
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hk) _)

end Hickerson
