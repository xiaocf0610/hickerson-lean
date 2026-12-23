module

public import Hickerson.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Bounding the interval length

We use the binary bound of Section 3 as input. After a single estimate with
natural logarithms, all comparisons are in the natural numbers. Squaring
the entries avoids fractional powers of two.
-/

namespace Hickerson
open Real

theorem clog_lower {n : ℕ} (hn : 97527 < n) : 17 ≤ Nat.clog 2 n :=
  (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)

theorem pow_lt_twice {n : ℕ} (hn : 1 < n) : 2 ^ Nat.clog 2 n < 2 * n := by
  have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
  have h' := Nat.clog_pos (by decide : 1 < 2) hn
  calc
    _ = 2 * 2 ^ (Nat.clog 2 n).pred := by
      rw [← pow_succ', ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos h']
    _ < _ := by omega

/-- The lower bound obtained by summing the logarithmic increments
`log ((n-d+i)/R) ≥ i/M` for `i=1,...,d`. -/
private theorem sum_increments {n d R M : ℕ} (hR : 0 < R)
    (hRn : R ≤ n - d) (hnM : n ≤ M) :
    (d : ℝ) * (d + 1) ≤ 2 * M * (log (W n d) - d * log R) := by
  induction d generalizing n with
  | zero => simp [W]
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hgap : R + (d + 1) ≤ n + 1 := by omega
      have hgap' : (R : ℝ) + (d + 1) ≤ n + 1 := by exact_mod_cast hgap
      have hM : (n : ℝ) + 1 ≤ M := by exact_mod_cast hnM
      have hR' : (0 : ℝ) < R := by exact_mod_cast hR
      have hx : (0 : ℝ) < n + 1 := by positivity
      have hdiv := log_le_sub_one_of_pos (div_pos hR' hx)
      rw [log_div hR'.ne' hx.ne'] at hdiv
      have hstep : (d : ℝ) + 1 ≤ (n + 1) * (log (n + 1) - log R) := by
        have hv := mul_le_mul_of_nonneg_left hdiv hx.le
        rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne'] at hv
        linarith
      have hpos : 0 ≤ log ((n : ℝ) + 1) - log R :=
        sub_nonneg.mpr (log_le_log hR' (by linarith))
      have hstep' := hstep.trans (mul_le_mul_of_nonneg_right hM hpos)
      have hprev := ih (n := n) (by omega) (by omega)
      have hw : (0 : ℝ) < n.descFactorial d := by
        exact_mod_cast Nat.descFactorial_pos.mpr (by omega : d ≤ n)
      unfold W at *
      rw [Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.cast_succ,
        log_mul hx.ne' hw.ne']
      linarith only [hstep', hprev]

/-- Two exponential comparisons needed for the length bound. -/
private theorem dyadic_bounds {w : ℕ} (hw : 17 ≤ w) :
    448 * w^2 ≤ 2^w ∧ 25 * w^4 ≤ 2^(w+4) := by
  induction w, hw using Nat.le_induction with
  | base => decide
  | succ w hw ih =>
    have h : 6 * (w + 1) ≤ 7 * w := by omega
    have h₂ := Nat.pow_le_pow_left h 2
    have h₄ := Nat.pow_le_pow_left h 4
    constructor
    · rw [pow_succ 2 w]
      linarith only [h₂, ih.1, Nat.zero_le (w^2)]
    · rw [show w.succ + 4 = w + 4 + 1 by omega, pow_succ 2 (w+4)]
      linarith only [h₄, ih.2, Nat.zero_le (w^4)]

/-- A slightly stronger intermediate estimate than the paper's
`8*d < 2^w`. It buys a full two bits in the second case of the proof. -/
private theorem short_interval {n d R w : ℕ} (hw : 17 ≤ w)
    (hn : n ≤ 2^w) (hR : 0 < R) (hRn : R ≤ n-d)
    (hb : W n d ≤ R^(w+d)) : 16*d < 2^w := by
  have h₁ := sum_increments hR hRn (le_refl n)
  have hwpos : (0 : ℝ) < W n d := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : d ≤ n)
  have h₂ := log_le_log hwpos (by exact_mod_cast hb : (W n d : ℝ) ≤ R^(w+d))
  rw [log_pow, Nat.cast_add] at h₂
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h₃ := log_le_log hR' (by exact_mod_cast (show R ≤ 2^w by omega) :
    (R : ℝ) ≤ 2^w)
  rw [log_pow] at h₃
  have h₄ : log R ≤ (7/10 : ℝ) * w := by
    have h₂' : log 2 ≤ 7/10 := by linarith [log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_left h₂' (Nat.cast_nonneg (α := ℝ) w)]
  have h₅ : log (W n d) - d * log R ≤ (7/10 : ℝ) * w^2 := by
    linarith [mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α := ℝ) w)]
  have h₆ : (5 : ℝ) * d^2 ≤ 7 * 2^w * (w : ℝ)^2 := by
    have hn' : (n : ℝ) ≤ 2^w := by exact_mod_cast hn
    linarith only [h₁, mul_le_mul_of_nonneg_left h₅ (show (0 : ℝ) ≤ 2*n by positivity),
      mul_le_mul_of_nonneg_right hn' (sq_nonneg (w : ℝ)), Nat.cast_nonneg (α := ℝ) d]
  have h₇ : 5*d^2 ≤ 7*2^w*w^2 := by exact_mod_cast h₆
  have h₈ := Nat.mul_le_mul_left (2^w) (dyadic_bounds hw).1
  by_contra! h
  linarith only [h₇, h₈, Nat.pow_le_pow_left h 2,
    show 0 < (2^w)^2 by positivity]

/-- Compare powers after squaring both sides of the binary bound. -/
private theorem compare_bits {n d R w s : ℕ} (hw : 17 ≤ w)
    (hn : 2^w < 2*n) (hshort : 16*d < 2^w)
    (hb : W n d ≤ R^(w+d)) (hRs : R^2 ≤ 2^s) :
    (2*w - 3)*d ≤ s*(w+d) := by
  have h₁ : 7*2^w ≤ 16*(n+1-d) := by omega
  have h₂ : 2^(2*w-3) ≤ (n+1-d)^2 := by
    have h₃ : 2^(2*w-3) * 8 = (2^w)^2 := by
      rw [show (8 : ℕ) = 2^3 by decide, ← pow_add, Nat.sub_add_cancel (by omega),
        mul_comm 2 w, pow_mul]
    linarith only [h₃, Nat.pow_le_pow_left h₁ 2, Nat.zero_le (2^(2*w-3))]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = (2^(2*w-3))^d := by rw [pow_mul]
    _ ≤ ((n+1-d)^2)^d := Nat.pow_le_pow_left h₂ d
    _ = ((n+1-d)^d)^2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (R^(w+d))^2 := Nat.pow_le_pow_left ((Nat.pow_sub_le_descFactorial n d).trans hb) 2
    _ = (R^2)^(w+d) := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (2^s)^(w+d) := Nat.pow_le_pow_left hRs _
    _ = _ := (pow_mul 2 s (w+d)).symm

/-- Lemma 3.4. The only input about the interval product, besides its
definition, is the binary upper bound from the preceding paragraph. -/
theorem length_lt {n d R : ℕ} (hn : 97527 < n)
    (hR : 0 < R) (hRn : R ≤ n-d)
    (hRw : R ≤ 2*d + 4*Nat.clog 2 n + 4)
    (hb : W n d ≤ R^(Nat.clog 2 n + d)) : d < 3 * Nat.clog 2 n := by
  set w := Nat.clog 2 n
  have hw : 17 ≤ w := clog_lower hn
  have hn₁ : n ≤ 2^w := Nat.le_pow_clog (by decide : 1 < 2) _
  have hn₂ : 2^w < 2*n := pow_lt_twice (by omega)
  have hshort := short_interval hw hn₁ hR hRn hb
  obtain ⟨h₂, h₄⟩ := dyadic_bounds hw
  have hs : 2*w - 3 + 3 = 2*w := by omega
  by_contra! h
  by_cases hd : d ≤ 2*w^2
  · have hsmall : R ≤ 5*w^2 := by
      nlinarith only [hd, hRw, hw]
    have hRs : R^2 ≤ 2^(w+4) := by
      refine (Nat.pow_le_pow_left hsmall 2).trans ?_
      rw [mul_pow, ← pow_mul]
      exact h₄
    have he := compare_bits hw hn₂ hshort hb hRs
    have hm := Nat.mul_le_mul_left (w-7) h
    have hm' : w - 7 + 7 = w := by omega
    linarith only [he, congrArg (· * d) hs, hm, congrArg (· * d) hm',
      congrArg (· * w) hm', Nat.mul_le_mul_left w hw, hw]
  · have hl : 4*R ≤ 2^w := by
      nlinarith only [hshort, hRw, h₂, hw]
    have hRs : R^2 ≤ 2^(2*w-4) := by
      have h' : R ≤ 2^(w-2) := by
        apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
        rw [show (4 : ℕ) = 2^2 by decide, ← pow_add, Nat.add_sub_of_le (by omega)]
        exact hl
      refine (Nat.pow_le_pow_left h' 2).trans_eq ?_
      rw [← pow_mul, show (w-2)*2 = 2*w-4 by omega]
    have he := compare_bits hw hn₂ hshort hb hRs
    have ht : 2*w - 4 + 4 = 2*w := by omega
    linarith only [he, congrArg (· * d) hs, congrArg (· * d) ht,
      congrArg (· * w) ht, hd, hw]

end Hickerson
