module

public import Hickerson.CutoffDecay
public import Hickerson.CutoffBits
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-!
# Sharper length bounds inside the endpoint cutoff

For the actual integer powers the prime support controls the largest
factorial index. A short list of explicit primes thus converts the
factorial bounds into upper bounds on the interval length.
-/

namespace Hickerson

set_option exponentiation.threshold 40000
set_option maxHeartbeats 900000

/-- Bit ranges for the sharpened estimate. In particular all lengths
of 15 or more disappear throughout the finite range. -/
def lengthCeiling (w : ℕ) : ℕ :=
  if w ≤ 115 then 6
  else if w ≤ 227 then 7
  else if w ≤ 487 then 8
  else if w ≤ 1027 then 9
  else if w ≤ 2093 then 10
  else if w ≤ 4223 then 11
  else if w ≤ 8477 then 12
  else if w ≤ 16997 then 13
  else 14

theorem lengthCeiling_le (w : ℕ) : lengthCeiling w ≤ 14 := by
  unfold lengthCeiling
  split_ifs <;> decide

variable {n d e P r w k p : ℕ} {xs : List ℕ}

private theorem product_bits (h : ∀ u ∈ xs, u.factorial ≤ (2^k)^u.factorial.factorization 2) :
    (xs.map Nat.factorial).prod ≤
      (2^k)^(xs.map (fun u => u.factorial.factorization 2)).sum := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (h u (by simp)) (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

private theorem length_bits (hc : Composite n d) (hr : Represents n d e xs)
    (hw : 17 ≤ w) (hwn : 2^w < 2*n)
    (h : ∀ u ∈ xs, u.factorial ≤ (2^k)^u.factorial.factorization 2) :
    (w-2)*d < k*(W n d).factorization 2 := by
  have hprod := product_bits h
  rw [hr.2.2, ← hr.val_eq, mul_comm e, pow_mul] at hprod
  have hW := (Nat.pow_le_pow_iff_left hr.1.ne').mp hprod
  have hgap := hc.gap
  have hpow : 2^(w-2)*4 = 2^w := by
    rw [show (4:ℕ) = 2^2 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hle : 2^(w-2) ≤ n+1-d := by omega
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul, pow_mul]
  exact (Nat.pow_le_pow_left hle d).trans_lt
    ((Nat.pow_sub_lt_descFactorial hc.1 hc.2.1.le).trans_le hW)

private theorem below_prime (hw : Window n d xs P r) (hp : p.Prime)
    (hp' : P < p) {u : ℕ} (hu : u ∈ xs) : u < p := by
  by_contra! h
  have hdvd := (hw.support p hp).mpr (h.trans (hw.rmax u hu))
  exact hp'.not_ge (hw.prime.2.2 p hp hdvd)

private theorem short_binary_val (hc : Composite n d) (hn : n ≤ 2^w) (hd : d ≤ 8) :
    (W n d).factorization 2 ≤ w+4 := by
  obtain ⟨i, _, h⟩ := slot (by have := hc.1; omega : 0 < d) hc.2.1.le Nat.prime_two
  have h₁ := Nat.factorization_le_of_le_pow (le_trans (Nat.sub_le n i) hn)
  have h₂ := (Nat.factorization_le_iff_dvd (d-1).factorial_ne_zero
    (Nat.factorial_ne_zero 7)).mpr (Nat.factorial_dvd_factorial (by omega)) 2
  have h₃ : (Nat.factorial 7).factorization 2 = 4 := by decide +kernel
  omega

private theorem compare_length {t : ℕ}
    (hk : 2+k < w) (hm : k*(w-1) ≤ (t+1)*(w-2-k))
    (ht : (w-2)*d < k*(w+(d-1))) (hd : 2 ≤ d) : d ≤ t := by
  by_contra! h
  have h₁ : w-2-k+k = w-2 := by omega
  have h₂ : w+(d-1) = w-1+d := by omega
  rw [h₂] at ht
  linarith only [hm, ht, Nat.mul_le_mul_right (w-2-k) h, congrArg (· * d) h₁]

private theorem short_range (hc : Composite n d) (hr : Represents n d e xs)
    (h : Window n d xs P r) (hw : 17 ≤ w) (hwn : 2^w < 2*n)
    (hnw : n ≤ 2^w) (hp : P ≤ w+35) (hw' : w ≤ 115) : d ≤ 6 := by
  have hd := hc.1
  have val := binary_val_bound (by omega : 0 < d) hc.2.1.le hnw
  have aux (k p : ℕ) (hpr : p.Prime) (hpp : P < p) (hp₁ : p ≤ 263)
      (hp₂ : ∀ u < p, (if u < 61 then 5 else if u < 131 then 6 else 7) ≤ k) :
      (w-2)*d < k*(W n d).factorization 2 := by
    apply length_bits hc hr hw hwn
    intro u hu
    have hu' := below_prime h hpr hpp hu
    exact binary_factorial_small (by omega) (hp₂ u hu')
  have ht (k p : ℕ) (hpr : p.Prime) (hpp : P < p) (hp₁ : p ≤ 263)
      (hp₂ : ∀ u < p, (if u < 61 then 5 else if u < 131 then 6 else 7) ≤ k) :
      (w-2)*d < k*(w+(d-1)) :=
    (aux k p hpr hpp hp₁ hp₂).trans_le (Nat.mul_le_mul_left k val)
  have h₈ : d ≤ 8 := by
    by_cases h₁ : w ≤ 25
    · have ht' := ht 5 61 (by norm_num) (by omega) (by decide) (by intro u hu; simp [hu])
      exact compare_length (by omega) (by omega) ht' hd
    by_cases h₂ : w ≤ 95
    · have ht' := ht 6 131 (by norm_num) (by omega) (by decide) (by intro u hu; split_ifs <;> omega)
      exact compare_length (by omega) (by omega) ht' hd
    have ht' := ht 7 263 (by norm_num) (by omega) (by decide) (by intro u hu; split_ifs <;> omega)
    exact compare_length (by omega) (by omega) ht' hd
  have hval := short_binary_val hc hnw h₈
  have hlow := binary_factorial_lower (by omega : P < 2^8)
  have hdiv := (Nat.factorization_le_iff_dvd P.factorial_ne_zero
    (W_pos hc.2.1.le).ne').mpr h.dvd 2
  by_contra! h₇
  have hL := Nat.mul_le_mul_left (w-2) h₇
  by_cases h₁ : w ≤ 48
  · have ht' := aux 5 61 (by norm_num) (by omega) (by decide) (by intro u hu; simp [hu])
    omega
  have ht' := aux 6 131 (by norm_num) (by omega) (by decide) (by intro u hu; split_ifs <;> omega)
  omega

/-- A refinement of Proposition 4.2 for endpoints below its cutoff. -/
theorem length_sharp (hc : Composite n d) (hr : Represents n d e xs)
    (hn : 97527 < n) (hn' : n ≤ 10^10000) : d ≤ lengthCeiling (Nat.clog 2 n) := by
  obtain ⟨P, r, h⟩ := window hc hr
  set w := Nat.clog 2 n
  have hw : 17 ≤ w := clog_lower hn
  have hw' : w ≤ 33220 := Nat.clog_le_of_le_pow (b := 2) (y := 33220)
    (hn'.trans decimal_endpoint_bits.2.1)
  have hnw : n ≤ 2^w := Nat.le_pow_clog (by decide) _
  have hwn : 2^w < 2*n := pow_lt_twice (by omega)
  have hd := hc.1
  have hd₁₉ : d ≤ 19 := by
    obtain ⟨R, hR, hRn, hRw, hb⟩ := binary_bound hc hr (by omega) hnw
    exact length_le_nineteen hn hn' hc.gap (by omega) hRn hRw hb
  have val := binary_val_bound (by omega : 0 < d) hc.2.1.le hnw
  have hp : P ≤ w+35 := by
    have hcap := h.cap hc hnw
    have hlow := binary_factorial_lower (by omega : P < 2^17)
    have hdiv := (Nat.factorization_le_iff_dvd P.factorial_ne_zero
      (W_pos hc.2.1.le).ne').mpr h.dvd 2
    omega
  have aux (k p : ℕ) (hk : 8 ≤ k) (hpr : p.Prime) (hpp : P < p)
      (hpk : 25*p ≤ 52*2^k) (hk' : 2+k < w) (hm : k*(w-1) ≤ (k+1)*(w-2-k)) :
      d ≤ k := by
    apply compare_length hk' hm _ hd
    refine lt_of_lt_of_le (length_bits hc hr hw hwn ?_) (Nat.mul_le_mul_left _ val)
    intro u hu
    have hu' := below_prime h hpr hpp hu
    exact binary_factorial_bits hk (by omega)
  unfold lengthCeiling
  split
  · exact short_range hc hr h hw hwn hnw hp (by omega)
  split
  · have ht : (w-2)*d < 7*(W n d).factorization 2 := by
      apply length_bits hc hr hw hwn
      intro u hu
      have hu' := below_prime h (by norm_num : Nat.Prime 263) (by omega) hu
      exact binary_factorial_small hu' (by split_ifs <;> omega)
    exact compare_length (by omega) (by omega) (ht.trans_le (Nat.mul_le_mul_left _ val)) hd
  split
  · exact aux 8 523 (by decide) (by norm_num) (by omega) (by decide) (by omega) (by omega)
  split
  · exact aux 9 1063 (by decide) (by norm_num) (by omega) (by decide) (by omega) (by omega)
  split
  · exact aux 10 2129 (by decide) (by norm_num) (by omega) (by decide) (by omega) (by omega)
  split
  · exact aux 11 4259 (by decide) (by norm_num) (by omega) (by decide) (by omega) (by omega)
  split
  · exact aux 12 8513 (by decide) (by norm_num) (by omega) (by decide) (by omega) (by omega)
  split
  · exact aux 13 17033 (by decide) (by norm_num) (by omega) (by decide) (by omega) (by omega)
  exact aux 14 34061 (by decide) (by norm_num) (by omega) (by decide) (by omega) (by omega)

theorem length_le_fourteen (hc : Composite n d) (hr : Represents n d e xs)
    (hn : 97527 < n) (hn' : n ≤ 10^10000) : d ≤ 14 :=
  (length_sharp hc hr hn hn').trans (lengthCeiling_le _)

#print axioms length_sharp

end Hickerson
