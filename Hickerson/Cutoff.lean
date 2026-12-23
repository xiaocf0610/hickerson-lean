module

public import Hickerson.CutoffBits

@[expose] public section

/-!
# Proposition 4.2

A single tangent-line bound on the logarithm handles the two comparisons
for all X above the cutoff. The estimate for length two instead uses an
exact integer comparison. All numerical margins are proved in the kernel.
-/

namespace Hickerson
open Real

set_option exponentiation.threshold 70000

/-- For an endpoint above the cutoff, `X = log n` exceeds 23025.
The integer comparison against a power of two suffices here. -/
private theorem log_endpoint {n : ℕ} (hn : 10^10000 < n) :
    23025 < log n := by
  have hpow : (2:ℝ)^33219 < n := by
    exact_mod_cast decimal_endpoint_bits.1.trans hn
  have h := log_lt_log (by positivity) hpow
  rw [log_pow] at h
  norm_num at h
  linarith only [h, log_two_gt_d9]

private theorem length_log {n d : ℕ} (hn : 1 < n)
    (hX : 23025 < log n) (hd : d < 3 * Nat.clog 2 n) :
    (d : ℝ) < 5 * log n := by
  have hb : (2:ℝ)^(Nat.clog 2 n) < 2*n := by exact_mod_cast pow_lt_twice hn
  have hn' : (0:ℝ) < n := by positivity
  have hw := log_lt_log (by positivity) hb
  rw [log_pow, log_mul (by norm_num) hn'.ne'] at hw
  have hd' : (d:ℝ) < 3 * (Nat.clog 2 n : ℝ) := by exact_mod_cast hd
  have hlo := mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n))
  linarith only [hX, hw, hd', hlo, log_two_lt_d9]

/-- Bound `log d` by the tangent line at 115125. -/
private theorem log_d_upper {d : ℕ} {X : ℝ} (hd : 2 ≤ d) (hdX : (d:ℝ) < 5 * X) :
    log d ≤ 11 + X / 23025 := by
  have hconst : log 115125 < 12 := by
    have h := log_lt_log (by norm_num : (0:ℝ) < 115125) (by norm_num : (115125:ℝ) < 2^17)
    rw [log_pow] at h
    norm_num at h
    linarith only [h, log_two_lt_d9]
  have hd' : (0:ℝ) < d := by positivity
  have h := log_le_sub_one_of_pos (by positivity : (0:ℝ) < d / 115125)
  rw [log_div hd'.ne' (by norm_num)] at h
  linarith only [hdX, hconst, h]

private theorem log_factorial_upper {d : ℕ} :
    log (d - 1).factorial ≤ (d:ℝ) * log d := by
  have h : (d-1).factorial ≤ d^d :=
    (Nat.factorial_le (Nat.sub_le _ _)).trans (Nat.factorial_le_pow d)
  have hpos : (0:ℝ) < (d-1).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [← log_pow]
  exact log_le_log hpos (by exact_mod_cast h)

private theorem log_W_lower {n d : ℕ} (hdn : 2*d < n) :
    (d:ℝ) * (log n - 1) ≤ log (W n d) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : (0:ℝ) < ↑(n+1-d) := by exact_mod_cast (show 0 < n+1-d by omega)
  have h := log_lt_log hn (by
    exact_mod_cast (show n < 2*(n+1-d) by omega) : (n:ℝ) < 2*↑(n+1-d))
  rw [log_mul (by norm_num) hp.ne'] at h
  have hbase : log n - 1 ≤ log ↑(n+1-d) := by linarith only [h, log_two_lt_d9]
  apply (mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (α := ℝ) d)).trans
  rw [← log_pow]
  exact log_le_log (pow_pos hp d) (by exact_mod_cast Nat.pow_sub_le_descFactorial n d)

/-- The analytic part of Proposition 4.2. Only the conclusion of
Lemma 3.4 is needed here, together with the assumptions on P and F. -/
theorem endpoint_le {n d P : ℕ} {F : ℝ}
    (hd : 2 ≤ d) (hdn : 2*d < n) (hp : P.factorial ∣ W n d)
    (hlen : d < 3*Nat.clog 2 n)
    (hs : 0.069 * log (W n d) < F + 1.472 * log (d-1).factorial + 3*d + 1)
    (hs2 : d=2 → 0.069 * log (W n d) < F+6)
    (ht : P ≤ 8000 → F < 4340 ∧ F+6 < 0.069 * max (66437*log 2) (log P.factorial))
    (hl : 8000 < P → F < 0.0676 * log P.factorial) : n ≤ 10^10000 := by
  by_contra! hn
  have hX := log_endpoint hn
  have hdX := length_log (by omega : 1 < n) hX hlen
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < W n d := Nat.descFactorial_pos.mpr (by omega)
  have hP : log P.factorial ≤ log (W n d) :=
    log_le_log (by exact_mod_cast Nat.factorial_pos P) (by exact_mod_cast Nat.le_of_dvd hpos hp)
  have hU := (log_factorial_upper (d := d)).trans
    (mul_le_mul_of_nonneg_left (log_d_upper hd hdX) (Nat.cast_nonneg (α := ℝ) d))
  have hL := log_W_lower hdn
  have hXd := mul_le_mul_of_nonneg_left hX.le (Nat.cast_nonneg (α := ℝ) d)
  by_cases hbig : 8000 < P
  · linarith only [hs, hl hbig, hP, hd', hU, hL, hXd]
  obtain ⟨hsmall, htight⟩ := ht (by omega)
  by_cases htwo : d = 2
  · have hw : (2:ℝ)^66437 < W n d := by
      rw [htwo]
      exact_mod_cast two_bits hn
    have h := log_lt_log (by positivity) hw
    rw [log_pow] at h
    have hmax : max (66437*log 2) (log P.factorial) ≤ log (W n d) :=
      max_le (by exact_mod_cast h.le) hP
    linarith only [hmax, htight, hs2 htwo]
  · have hd₃ : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
    linarith only [hs, hsmall, hd₃, hU, hL, hXd]

/-- Proposition 4.2 in the range above 97527. The arguments correspond
respectively to the factorial divisibility statement, the binary cap,
Lemma 3.2 (both parts), and Lemma 4.1 (both parts). -/
theorem cutoff_of_estimates {n d P : ℕ} {F : ℝ}
    (hn : 97527 < n) (hd : 2 ≤ d) (hdn : 2*d < n) (hp : P.factorial ∣ W n d)
    (hb : ∃ R : ℕ, 32 ≤ R ∧ R ≤ n-d ∧ R ≤ 2*d+4*Nat.clog 2 n+4 ∧
      W n d ≤ R^(Nat.clog 2 n+d))
    (hs : 0.069 * log (W n d) < F + 1.472 * log (d-1).factorial + 3*d + 1)
    (hs2 : d=2 → 0.069 * log (W n d) < F+6)
    (ht : P ≤ 8000 → F < 4340 ∧ F+6 < 0.069 * max (66437*log 2) (log P.factorial))
    (hl : 8000 < P → F < 0.0676 * log P.factorial) : n ≤ 10^10000 ∧ d ≤ 19 := by
  obtain ⟨R, hR, hRn, hRw, hw⟩ := hb
  have hR' : 0 < R := by omega
  have hlen := length_lt hn hR' hRn hRw hw
  have hend := endpoint_le hd hdn hp hlen hs hs2 ht hl
  exact ⟨hend, length_le_nineteen hn hend hdn hR' hRn hRw hw⟩

end Hickerson
