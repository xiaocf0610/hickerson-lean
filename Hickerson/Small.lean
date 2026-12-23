module

public import Hickerson.Defs

@[expose] public section

/-!
# Exhaustion of the small range

The kernel finds prime separators by testing coprimality with a factorial.
Between two separators, compute a common multiple F of the factorials dividing
the product of the entire gap. Every prime divisor of a candidate window must
divide F. Hence even its final pair must divide F^34, since each entry is at
most 2^17. Only for pairs passing this test do we inspect individual lengths.

All numerical checks below are closed reductions in the Lean kernel.
-/

set_option autoImplicit false

namespace Hickerson
namespace Small

def Six (n d : ℕ) : Prop :=
  Good n d ∨ (n = 25 ∧ d = 2) ∨ (n = 81 ∧ d = 2) ∨ (n = 225 ∧ d = 2)

def Covers (lo hi : ℕ) : Prop :=
  ∀ {n d P : ℕ}, lo ≤ n → n ≤ hi → n ≤ 97527 → Composite n d →
    LargestPrime (W n d) P → P.factorial ∣ W n d → Six n d

/-! ## Divisibility tests -/

private theorem suffix {n t d : ℕ} (ht : t ≤ d) : W n t ∣ W n d := by
  unfold W
  rw [← Nat.descFactorial_mul_descFactorial (n := n) ht]
  exact dvd_mul_left _ _

private theorem subwindow {lo hi n d : ℕ} (hd : d ≤ n - lo)
    (hn : n ≤ hi) (hl : lo ≤ n) : W n d ∣ W hi (hi - lo) := by
  apply dvd_trans (suffix hd)
  unfold W
  rw [← Nat.descFactorial_mul_descFactorial (n := hi) (k := hi - n)
    (m := hi - lo) (by omega), show hi - (hi - n) = n by omega,
    show hi - lo - (hi - n) = n - lo by omega]
  exact dvd_mul_right _ _

/-- Each prime in the suffix divides P!, and its exponent is at most 17t. -/
private theorem smooth {n d P t f : ℕ} (hn : n ≤ 97527) (hd : d < n)
    (hp : LargestPrime (W n d) P) (ht : t ≤ d) (hf : P.factorial ∣ f) :
    W n t ∣ f ^ (17 * t) := by
  apply dvd_trans _ (pow_dvd_pow_of_dvd hf (17 * t))
  have hne : W n t ≠ 0 := fun h => by
    have := Nat.descFactorial_eq_zero_iff_lt.mp h
    omega
  apply (Nat.factorization_prime_le_iff_dvd hne
    (pow_ne_zero _ (Nat.factorial_pos P).ne')).mp
  intro p pp
  by_cases h : p ∣ W n t
  · have hpP := hp.2.2 p pp (dvd_trans h (suffix ht))
    have hpos := (pp.dvd_iff_one_le_factorization (Nat.factorial_pos P).ne').mp
      (Nat.dvd_factorial pp.pos hpP)
    have bound : W n t ≤ p ^ (17 * t) := by
      rw [pow_mul]
      exact (Nat.descFactorial_le_pow n t).trans
        (Nat.pow_le_pow_left ((hn.trans (by decide : 97527 ≤ 2^17)).trans
          (Nat.pow_le_pow_left pp.two_le 17)) t)
    rw [Nat.factorization_pow]
    change (W n t).factorization p ≤ 17 * t * P.factorial.factorization p
    exact (Nat.factorization_le_of_le_pow bound).trans (Nat.le_mul_of_pos_right _ hpos)
  · rw [Nat.factorization_eq_zero_of_not_dvd h]
    exact Nat.zero_le _

/-- Starting at k! = f, try (k+1)!, (k+2)!, ... until divisibility fails.
Returning w on fuel exhaustion is conservative, so fuel affects only speed. -/
def factorialBound (w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => w
  | m+1, j, f =>
    if w % (j*f) == 0 then factorialBound w m (j+1) (j*f) else f

private theorem factorialBound_dvd {w P : ℕ} (h : P.factorial ∣ w) (fuel k : ℕ) :
    P.factorial ∣ factorialBound w fuel (k+1) k.factorial := by
  induction fuel generalizing k with
  | zero => exact h
  | succ m ih =>
    rw [factorialBound, ← Nat.factorial_succ]
    split
    · exact ih (k+1)
    · rename_i fail
      apply Nat.factorial_dvd_factorial
      by_contra! hlt
      exact fail (beq_iff_eq.mpr
        (Nat.dvd_iff_mod_eq_zero.mp ((Nat.factorial_dvd_factorial hlt).trans h)))

def test (n d : ℕ) : Bool :=
  let w := W n d
  let f := factorialBound w (d+12) 2 1
  f^(17*d) % w != 0 ||
    (d == 2 && (n == 9 || n == 16 || n == 25 || n == 81 || n == 225)) ||
    (d == 3 && n == 10)

private theorem test_sound {n d P : ℕ} (hn : n ≤ 97527) (hc : Composite n d)
    (hp : LargestPrime (W n d) P) (hf : P.factorial ∣ W n d)
    (ok : test n d = true) : Six n d := by
  have h : factorialBound (W n d) (d+12) 2 1 ^ (17*d) % W n d = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (smooth hn hc.2.1 hp le_rfl
      (factorialBound_dvd hf (d+12) 1))
  simp only [test, h, bne_self_eq_false, Bool.false_or, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq] at ok
  unfold Six Good
  omega

/-- Check lengths from 2 through m+1 at endpoint n. -/
def lengths (n : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 => test n (m+2) && lengths n m

private theorem lengths_sound {n d m : ℕ} (hd : 2 ≤ d) (hm : d ≤ m + 1)
    (ok : lengths n m = true) : test n d = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [lengths, Bool.and_eq_true] at ok
    rcases hm.eq_or_lt with h | h
    · exact h.symm ▸ ok.1
    · exact ih (by omega) ok.2

/-! ## A whole gap -/

def pairs (lo t : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 =>
    let n := lo+m+2
    (t % (n*(n-1)) != 0 || lengths n (m+1)) && pairs lo t m

private theorem pairs_sound {lo n d t m : ℕ} (hd : 2 ≤ d) (hlo : d ≤ n - lo)
    (hhi : n ≤ lo + m + 1) (h : n * (n-1) ∣ t)
    (ok : pairs lo t m = true) : test n d = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [pairs, Bool.and_eq_true] at ok
    by_cases heq : lo + m + 2 = n
    · have hx := ok.1
      simp only [heq, Nat.dvd_iff_mod_eq_zero.mp h, bne_self_eq_false, Bool.false_or] at hx
      exact lengths_sound hd (by omega) hx
    · exact ih (by omega) ok.2

def gap (lo hi : ℕ) : Bool :=
  let d := hi-lo
  let f := factorialBound (W hi d) (d+12) 2 1
  pairs lo (f^34) (d-1)

private theorem gap_sound {lo hi : ℕ} (prime : lo.Prime)
    (ok : gap lo hi = true) : Covers lo hi := by
  intro n d P hl hh hn hc hp hf
  have hd := hc.1
  have hlo : d ≤ n - lo := by
    have := hc.2.1
    have := not_lt.mp (fun h => hc.2.2 lo h hl prime)
    omega
  have hdiv := hf.trans (subwindow hlo hh hl)
  have pair := smooth hn hc.2.1 hp hd (factorialBound_dvd hdiv (hi-lo+12) 1)
  rw [show W n 2 = n * (n-1) by
    simp [W, Nat.descFactorial_succ, Nat.mul_comm]] at pair
  apply test_sound hn hc hp hf
  exact pairs_sound hd hlo (m := hi-lo-1) (by omega) pair ok

/-! ## Finding prime separators -/

def separator (p : ℕ) : Bool :=
  (1 < p) && (Nat.gcd p (Nat.factorial (if 312 < p then 312 else p.sqrt)) == 1)

private theorem separator_prime {p : ℕ} (hp : p ≤ 97527)
    (h : separator p = true) : p.Prime := by
  simp only [separator, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro m hm hs hmp
  have hle : m ≤ if 312 < p then 312 else p.sqrt := by
    have : p.sqrt < 313 := Nat.sqrt_lt.mpr (by omega)
    split <;> omega
  have hg := Nat.dvd_gcd hmp (Nat.dvd_factorial (by omega) hle)
  rw [h.2] at hg
  have := Nat.eq_one_of_dvd_one hg
  omega

/-- Scan downwards. When p is certified prime, check the current gap above p,
then resume with upper endpoint p-1. The lower cut must itself be prime. -/
def scan (lo : ℕ) : ℕ → ℕ → Bool
  | 0, hi => separator lo && gap lo hi
  | m+1, hi =>
    let p := lo + m + 1
    if separator p then gap p hi && scan lo m (p-1)
    else scan lo m hi

theorem scan_sound {lo m hi : ℕ} (ok : scan lo m hi = true) : Covers lo hi := by
  induction m generalizing hi with
  | zero =>
    rw [scan, Bool.and_eq_true] at ok
    intro n d P hl hh hn hc hp hf
    exact gap_sound (separator_prime (hl.trans hn) ok.1) ok.2 hl hh hn hc hp hf
  | succ m ih =>
    rw [scan] at ok
    split at ok
    · rename_i sep
      rw [Bool.and_eq_true] at ok
      intro n d P hl hh hn hc hp hf
      by_cases h : lo + m + 1 ≤ n
      · exact gap_sound (separator_prime (h.trans hn) sep) ok.1 h hh hn hc hp hf
      · exact ih ok.2 hl (by omega) hn hc hp hf
    · exact ih ok

theorem splice {lo m hi : ℕ} (left : scan lo (m-1-lo) (m-1) = true) (right : Covers m hi) :
    Covers lo hi := by
  intro n d P hl hh hn hc hp hf
  by_cases h : m ≤ n
  · exact right h hh hn hc hp hf
  · exact scan_sound left hl (by omega) hn hc hp hf

/-! ## Exhaustion

Cuts are primes near multiples of 2000. They only control the cost of a
single kernel check. The `splice` rule proves that adjacent checks meet.
-/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
theorem full : Covers 2 97527 := by
  refine splice (m := 2003) (by decide +kernel) ?_
  refine splice (m := 4001) (by decide +kernel) ?_
  refine splice (m := 6007) (by decide +kernel) ?_
  refine splice (m := 8009) (by decide +kernel) ?_
  refine splice (m := 10007) (by decide +kernel) ?_
  refine splice (m := 12007) (by decide +kernel) ?_
  refine splice (m := 14009) (by decide +kernel) ?_
  refine splice (m := 16001) (by decide +kernel) ?_
  refine splice (m := 18013) (by decide +kernel) ?_
  refine splice (m := 20011) (by decide +kernel) ?_
  refine splice (m := 22003) (by decide +kernel) ?_
  refine splice (m := 24001) (by decide +kernel) ?_
  refine splice (m := 26003) (by decide +kernel) ?_
  refine splice (m := 28001) (by decide +kernel) ?_
  refine splice (m := 30011) (by decide +kernel) ?_
  refine splice (m := 32003) (by decide +kernel) ?_
  refine splice (m := 34019) (by decide +kernel) ?_
  refine splice (m := 36007) (by decide +kernel) ?_
  refine splice (m := 38011) (by decide +kernel) ?_
  refine splice (m := 40009) (by decide +kernel) ?_
  refine splice (m := 42013) (by decide +kernel) ?_
  refine splice (m := 44017) (by decide +kernel) ?_
  refine splice (m := 46021) (by decide +kernel) ?_
  refine splice (m := 48017) (by decide +kernel) ?_
  refine splice (m := 50021) (by decide +kernel) ?_
  refine splice (m := 52009) (by decide +kernel) ?_
  refine splice (m := 54001) (by decide +kernel) ?_
  refine splice (m := 56003) (by decide +kernel) ?_
  refine splice (m := 58013) (by decide +kernel) ?_
  refine splice (m := 60013) (by decide +kernel) ?_
  refine splice (m := 62003) (by decide +kernel) ?_
  refine splice (m := 64007) (by decide +kernel) ?_
  refine splice (m := 66029) (by decide +kernel) ?_
  refine splice (m := 68023) (by decide +kernel) ?_
  refine splice (m := 70001) (by decide +kernel) ?_
  refine splice (m := 72019) (by decide +kernel) ?_
  refine splice (m := 74017) (by decide +kernel) ?_
  refine splice (m := 76001) (by decide +kernel) ?_
  refine splice (m := 78007) (by decide +kernel) ?_
  refine splice (m := 80021) (by decide +kernel) ?_
  refine splice (m := 82003) (by decide +kernel) ?_
  refine splice (m := 84011) (by decide +kernel) ?_
  refine splice (m := 86011) (by decide +kernel) ?_
  refine splice (m := 88001) (by decide +kernel) ?_
  refine splice (m := 90001) (by decide +kernel) ?_
  refine splice (m := 92003) (by decide +kernel) ?_
  refine splice (m := 94007) (by decide +kernel) ?_
  refine splice (m := 96001) (by decide +kernel) ?_
  exact scan_sound (m := 97527-96001) (by decide +kernel)

end Small

/-- The six possible windows satisfying the prime factorial test, for n ≤ 97527. -/
theorem small_cases {n d P : ℕ} (hc : Composite n d) (hp : LargestPrime (W n d) P)
    (hf : P.factorial ∣ W n d) (hn : n ≤ 97527) :
    Good n d ∨ (n = 25 ∧ d = 2) ∨ (n = 81 ∧ d = 2) ∨ (n = 225 ∧ d = 2) :=
  Small.full (hc.1.trans hc.2.1.le) hn hn hc hp hf

#print axioms small_cases
end Hickerson
