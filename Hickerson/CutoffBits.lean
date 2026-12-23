module

public import Hickerson.Length

@[expose] public section

/-! # Exact binary estimates for the endpoint and residual lengths -/

namespace Hickerson

set_option exponentiation.threshold 70000

theorem decimal_endpoint_bits : 2^33219 < (10:ℕ)^10000 ∧ (10:ℕ)^10000 ≤ 2^33220 ∧
    2^66437 < ((10:ℕ)^10000)^2 := by decide +kernel

/-- At length two, both entries are at least the decimal cutoff. -/
theorem two_bits {n : ℕ} (hn : 10^10000 < n) : 2^66437 < W n 2 := by
  have h : 10^10000 ≤ n + 1 - 2 := by omega
  exact decimal_endpoint_bits.2.2.trans_le
    ((Nat.pow_le_pow_left h 2).trans (Nat.pow_sub_le_descFactorial n 2))

/-- A four-case proof of the upper bound in the finite length computation.
The inequalities express `s < w-2` and `w*s/(w-2-s) < 20` without subtraction
or division. The bit length here is `Nat.log 2 (10*w+4) + 1`. -/
theorem length_bit_bound {w : ℕ} (hw : 17 ≤ w) (hw' : w ≤ 33220) :
    let s := Nat.log 2 (10*w+4) + 1
    2 + s < w ∧ w*s + 20*(2+s) < 20*w := by
  let s := Nat.log 2 (10*w+4) + 1
  have aux (k : ℕ) (hb : 10*w+4 < 2^k) (hk : 2+k < w)
      (hcmp : w*k + 20*(2+k) < 20*w) :
      2+s < w ∧ w*s + 20*(2+s) < 20*w := by
    have hs : s ≤ k := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hb
    have hsm := Nat.mul_le_mul_left w hs
    omega
  by_cases h₁ : w ≤ 25
  · exact aux 8 (by omega) (by omega) (by omega)
  by_cases h₂ : w ≤ 101
  · exact aux 10 (by omega) (by omega) (by omega)
  by_cases h₃ : w ≤ 6553
  · exact aux 16 (by omega) (by omega) (by omega)
  exact aux 19 (by omega) (by omega) (by omega)

/-- The finite part of Proposition 4.2. -/
theorem length_le_nineteen {n d R : ℕ}
    (hn : 97527 < n) (hn' : n ≤ 10^10000) (hdn : 2*d < n)
    (hR : 0 < R) (hRn : R ≤ n-d)
    (hRw : R ≤ 2*d + 4*Nat.clog 2 n + 4)
    (hb : W n d ≤ R^(Nat.clog 2 n + d)) : d ≤ 19 := by
  have hd := length_lt hn hR hRn hRw hb
  set w := Nat.clog 2 n
  let s := Nat.log 2 (10*w+4) + 1
  have hw : 17 ≤ w := clog_lower hn
  have hw' : w ≤ 33220 := Nat.clog_le_of_le_pow (hn'.trans decimal_endpoint_bits.2.1)
  have hwlt : 2^w < 2*n := pow_lt_twice (by omega)
  have hpow : 2^(w-2) * 4 = 2^w := by
    rw [show (4 : ℕ) = 2^2 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
  have h₁ : 2^(w-2) ≤ n+1-d := by omega
  have h₂ : R ≤ 2^s :=
    le_trans (show R ≤ 10*w+4 by omega) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have he : (w-2)*d ≤ s*(w+d) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul, pow_mul]
    exact (Nat.pow_le_pow_left h₁ d).trans
      ((Nat.pow_sub_le_descFactorial n d).trans (hb.trans (Nat.pow_le_pow_left h₂ _)))
  obtain ⟨hs, hcmp⟩ := length_bit_bound hw hw'
  change 2+s < w at hs
  change w*s + 20*(2+s) < 20*w at hcmp
  by_contra! hd'
  have h₃ : 20 * (w-(2+s)) ≤ d * (w-(2+s)) := Nat.mul_le_mul_right _ hd'
  have h₄ : w-(2+s)+(2+s) = w := by omega
  have h₅ : w-2+2 = w := by omega
  linarith only [he, hcmp, h₃, h₄, congrArg (· * d) h₄, congrArg (· * d) h₅]

end Hickerson
