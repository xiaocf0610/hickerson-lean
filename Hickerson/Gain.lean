module

public import Hickerson.AnalyticDefs
public import Hickerson.GainAverage
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
Proposition 2.1 from a single ordered height estimate. `HeightInput` states
the remaining input for one algebraic point. Both applications use the same
ordering at all primes. The two global estimates are then averaged.
-/
noncomputable section
namespace Hickerson.Gain
open Real

def support (Z : ℕ) : Finset ℕ := insert 2 (insert 3 Z.primeFactors)

def orderedGain (B C : ℕ) : ℝ :=
  ∑ p ∈ support (B*C), g p ((B*C).factorization p) (decide (p ∣ B)) * log (p : ℝ)

def budget (H : ℝ) : ℝ := max (9 + log 2 / 3) (H / 3 + 5 / 3 * log 2)

def correction (t : ℝ) : ℝ :=
  2 * log t + 2 * (t * log t / (t-1) - log (t-1)) - 483 / 100

/-- The missing height argument is isolated here, without any choice of
order depending on the prime and before estimating the global constants. -/
def HeightInput : Prop :=
  ∀ B C : ℕ, 0 < B → 0 < C → B.Coprime C →
    1 ≤ Nat.dist B C → Nat.dist B C ≤ 2 →
    orderedGain B C ≤ budget (log (↑(max B C) : ℝ)) + log 3 / 2 +
      max 0 (log 3 + correction q)

/-- The two constants used by the hexagonal cover. -/
def weightLog (short : Bool) : ℝ := if short then log (4 / 3) / 4 else log 12 / 4

theorem exp_radius (j : Bool) : exp (-weightLog j / 2) * √q = √(r j) := by
  have hq : 0 < q := lt_trans zero_lt_one q_gt_one
  have ha : 0 < a j := by cases j <;> norm_num [a]
  have hw : weightLog j = log ((a j)⁻¹) / 4 := by cases j <;> norm_num [weightLog, a]
  rw [hw, Real.log_inv, r_eq, Real.sqrt_mul hq.le, mul_comm (√q)]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le, Real.rpow_def_of_pos ha]
  congr 1
  ring

theorem phi_eq (j : Bool) (c h : ℝ) :
    phi j c h =
      2 / (q - 1) * (exp (-weightLog j / 2) * √q * √(h * (2 * c - h)) - c) := by
  have hr : 0 ≤ r j := by unfold r q; positivity
  rw [exp_radius, phi, mul_assoc (r j), Real.sqrt_mul hr]

def budgetWeight (p : ℕ) : ℝ := if p = 2 then 1 / 3 else 0

theorem finite_budget (Z : ℕ) (H : ℝ) :
    9 + ∑ p ∈ support Z, budgetWeight p * log p ≤ budget H := by
  have h2 : 2 ∈ support Z := by simp [support]
  simp only [budgetWeight, ite_mul, zero_mul, Finset.sum_ite_eq',
    ite_eq_left h2, Nat.cast_ofNat]
  apply le_trans _ (le_max_left _ _)
  exact le_of_eq (by ring)

/-- The two real numbers u and v stand for the complex absolute values
of the algebraic integers at the chosen embedding. -/
theorem archimedean_budget (H u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hu' : u ≤ 2 * exp (H / 2)) (hv' : v ≤ 2 * exp (H / 2)) :
    log (u ^ ((2 : ℝ) / 3) + v ^ ((2 : ℝ) / 3)) ≤ budget H := by
  have ht : 0 ≤ (2 : ℝ) / 3 := by norm_num
  calc
    _ ≤ log (2 * (2 * exp (H / 2)) ^ ((2 : ℝ) / 3)) := by
      apply Real.log_le_log (by positivity)
      rw [two_mul]
      exact add_le_add (Real.rpow_le_rpow hu.le hu' ht) (Real.rpow_le_rpow hv.le hv' ht)
    _ = H / 3 + 5 / 3 * log 2 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_exp]
      ring
    _ ≤ budget H := le_max_right _ _

theorem support_prime {p Z : ℕ} (hp : p ∈ support Z) : p.Prime := by
  simp only [support, Finset.mem_insert] at hp
  rcases hp with rfl | rfl | h
  · decide
  · decide
  · exact (Nat.mem_primeFactors.mp h).1

theorem g_zero_outside {p Z : ℕ} (hp : p ∉ support Z) (j : Bool) :
    g p (Z.factorization p) j = 0 := by
  simp only [support, Finset.mem_insert, not_or] at hp
  have hz : Z.factorization p = 0 := Finsupp.notMem_support_iff.mp hp.2.2
  simp [g, hz, w, loss, hp.1, hp.2.1]

private theorem sum_support (Z : ℕ) (f : ℕ → ℝ) (hf : f 0 = 0) :
    (∑ p ∈ support Z, f (Z.factorization p) * log p) =
      ∑ p ∈ Z.primeFactors, f (Z.factorization p) * log p := by
  symm
  apply Finset.sum_subset
  · intro p hp
    simp [support, hp]
  · intro p _ hp
    have hz : Z.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    rw [hz, hf, zero_mul]

theorem sum_log (Z : ℕ) :
    (∑ p ∈ support Z, (Z.factorization p : ℝ) * log p) = log Z := by
  rw [sum_support Z (fun n => (n : ℝ)) (by simp)]
  exact (Real.log_nat_eq_sum_factorization Z).symm

theorem sum_cost (Z : ℕ) :
    (∑ p ∈ support Z, E (Z.factorization p) * log p) = V Z :=
  sum_support Z E (by norm_num [E, cost])

theorem gain_swap {B C p : ℕ} (hcop : B.Coprime C) (hp : p.Prime) :
    g p ((B*C).factorization p) (decide (p ∣ C)) =
      g p ((B*C).factorization p) (!(decide (p ∣ B))) := by
  by_cases h : (B*C).factorization p = 0
  · simp [h, g]
  have hd := hp.dvd_mul.mp (Nat.dvd_of_factorization_pos h)
  by_cases hb : p ∣ B
  · have hc : ¬ p ∣ C := fun hc =>
      hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hb hc)
    simp [hb, hc]
  · simp [hb, hd.resolve_left hb]

private theorem average_weighted (B C p : ℕ) (hcop : B.Coprime C) (hp : p.Prime) :
    rho * ((↑((B*C).factorization p) : ℝ) * log p) - E ((B*C).factorization p) * log p ≤
    (1 / 2) * (g p ((B*C).factorization p) (decide (p ∣ B)) * log p) +
    (1 / 2) * (g p ((B*C).factorization p) (decide (p ∣ C)) * log p) +
    (if p = 2 then 3 / 2 * log p else 0) + (if p = 3 then 11 / 5 * log p else 0) := by
  have hl : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have h := mul_le_mul_of_nonneg_right
    (average p ((B*C).factorization p) (decide (p ∣ B))) hl
  rw [gain_swap hcop hp]
  rw [add_mul, add_mul, ite_mul, ite_mul, zero_mul] at h
  linarith only [h]

theorem two_orders (B C : ℕ) (hcop : B.Coprime C) :
    rho * log (↑(B*C) : ℝ) - V (B*C) ≤
      (orderedGain B C + orderedGain C B) / 2 + 3 / 2 * log 2 + 11 / 5 * log 3 := by
  have h := Finset.sum_le_sum (s := support (B*C))
    fun p hp => average_weighted B C p hcop (support_prime hp)
  have h2 : 2 ∈ support (B*C) := by simp [support]
  have h3 : 3 ∈ support (B*C) := by simp [support]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_log, sum_cost, Finset.sum_ite_eq', ite_eq_left h2, ite_eq_left h3,
    Nat.cast_ofNat] at h
  unfold orderedGain
  rw [Nat.mul_comm C B]
  linarith only [h]

theorem log_two : log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
theorem log_three : log 3 < 11 / 10 := by linarith [Real.log_three_lt_d9]

theorem log_q : log q < 118 / 100 := by
  have h := Real.log_le_log (x := q) (y := 3 * (10081 / 10000) ^ 10)
    (by norm_num [q]) (by norm_num [q])
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith [Real.log_three_lt_d9, Real.log_le_sub_one_of_pos
    (show 0 < (10081 : ℝ) / 10000 by norm_num)]

theorem log_q_sub_one : 8 / 10 < log (q-1) := by
  rw [show q - 1 = (3 : ℝ)^2 / 2^2 by norm_num [q],
    Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]

theorem correction_bound : max 0 (log 3 + correction q) < 79 / 180 := by
  have hq : correction q = 2 * log q + 2 * (13 / 9 * log q - log (q-1)) - 483 / 100 := by
    unfold correction q
    ring
  rw [hq]
  exact max_lt (by norm_num) (by linarith [log_three, log_q, log_q_sub_one])

theorem global_constant :
    (5 / 3 + 3 / 2) * log 2 + (1 / 2 + 11 / 5 + 1 / 6) * log 3 +
      max 0 (log 3 + correction q) < 1307 / 225 := by
  linarith only [log_two, log_three, correction_bound]

theorem rho_slack : rho - 1 / 6 - 69 / 1000 = 1 / 300000 := by norm_num [rho]

theorem budget_bound (H L v : ℝ) (hL : 0 ≤ L) (hv : 0 ≤ v)
    (hmax : L ≤ 2 * H) (hratio : 2 * H ≤ L + log 3)
    (h : rho * L - v ≤ budget H + log 3 / 2 + max 0 (log 3 + correction q) +
       3 / 2 * log 2 + 11 / 5 * log 3) :
    69 / 1000 * L < v + 6 := by
  rcases le_total (H / 3 + 5 / 3 * log 2) (9 + log 2 / 3) with hsmall | hlarge
  · have hl2 : 0 < log 2 := Real.log_pos (by norm_num)
    linarith only [hsmall, hmax, hl2, hv]
  · rw [budget, max_eq_right hlarge] at h
    have hgap : 0 ≤ (rho - 1 / 6 - 69 / 1000) * L := by
      rw [rho_slack]
      positivity
    linarith only [h, hratio, hgap, global_constant]

theorem log_ratio (B C : ℕ) (hB : 0 < B) (hC : 0 < C) (hd : Nat.dist B C ≤ 2) :
    log (↑(B*C) : ℝ) ≤ 2 * log (↑(max B C) : ℝ) ∧
    2 * log (↑(max B C) : ℝ) ≤ log (↑(B*C) : ℝ) + log 3 := by
  have hprod : min B C * max B C = B*C := by
    rcases le_total B C with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, Nat.mul_comm]
  rw [Nat.dist_eq_max_sub_min] at hd
  have h3 : max B C ≤ 3 * min B C := by omega
  have h1 : B*C ≤ max B C ^ 2 := by
    rw [← hprod, sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have h2 : max B C ^ 2 ≤ (B*C)*3 := by
    rw [← hprod, Nat.mul_comm _ 3, ← Nat.mul_assoc, sq]
    exact Nat.mul_le_mul_right _ h3
  have hl1 := Real.log_le_log (x := (↑(B*C) : ℝ)) (y := (↑(max B C) : ℝ)^2)
    (by positivity) (by exact_mod_cast h1)
  have hl2 := Real.log_le_log (x := (↑(max B C) : ℝ)^2) (y := (↑(B*C) : ℝ) * 3)
    (by positivity) (by exact_mod_cast h2)
  rw [Real.log_mul (by positivity) (by norm_num)] at hl2
  rw [Real.log_pow] at hl1 hl2
  norm_num only [Nat.cast_ofNat] at hl1 hl2
  exact ⟨hl1, hl2⟩

theorem pair_of_height (hh : HeightInput) : PairEstimate := by
  intro B C hB hC hcop h1 h2
  have hbc := hh B C hB hC hcop h1 h2
  rw [Nat.dist_comm] at h1 h2
  have hcb := hh C B hC hB hcop.symm h1 h2
  rw [max_comm C B] at hcb
  rw [Nat.dist_comm] at h2
  obtain ⟨hmax, hratio⟩ := log_ratio B C hB hC h2
  have hL : 0 ≤ log (↑(B*C) : ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ B*C from Nat.mul_pos hB hC))
  have hv : 0 ≤ V (B*C) := by
    apply Finset.sum_nonneg
    intro p hp
    apply mul_nonneg (by unfold E; positivity)
    exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le)
  apply budget_bound _ _ _ hL hv hmax hratio
  linarith only [hbc, hcb, two_orders B C hcop]

/-- Sufficient local conditions after the jet estimates. The first branch
uses (I) with zero valuation. The other branches use the common depth m/2. -/
def LocalTest (p m : ℕ) (j : Bool) (y : ℝ) : Prop :=
  ((m = 0 ∨ (p = 3 ∧ m ≤ 4)) ∧ 0 ≤ loss p m ∧
      y ≤ -w p / 2 + min 0 (|(0 : ℝ)| / 3 - loss p m)) ∨
  (0 < m ∧ 3 * w p / 2 < (m : ℝ) / 2 ∧
    (y ≤ 2 * f p j + min 0 (depth p j ((m : ℝ) / 2) - 1) ∨
      ∃ c h : ℝ, 0 ≤ h ∧ h ≤ c ∧ c ≤ depth p j ((m : ℝ) / 2) ∧
        h ≤ depth p j ((m : ℝ) / 2) - 1 ∧
        y ≤ 2 * f p j +
          2 / (q - 1) * (exp (-weightLog j / 2) * √q * √(h * (2 * c - h)) - c)))

theorem local_test (p m : ℕ) (j : Bool) : LocalTest p m j (g p m j) := by
  simpa only [LocalTest, admissibleA, phi_eq] using local_bound p m j

/-- A version of the outstanding height input that leaves the real choices
of gains and budget free. Establishing this proposition requires the
algebraic point, its valuation and jet estimates, and the cyclic theorem. -/
def LocalHeightInput : Prop :=
  ∀ B C : ℕ, 0 < B → 0 < C → B.Coprime C →
    1 ≤ Nat.dist B C → Nat.dist B C ≤ 2 →
  ∀ (G : ℕ → ℝ) (A : ℝ), 1 < q →
    (∀ p, p ∉ support (B*C) → G p = 0) →
    (∀ p : ℕ, p.Prime →
      LocalTest p ((B*C).factorization p) (decide (p ∣ B)) (G p)) →
    9 + (∑ p ∈ support (B*C), budgetWeight p * log p) ≤ A →
    (∀ u v : ℝ, 0 < u → 0 < v →
      u ≤ 2 * exp (log (↑(max B C) : ℝ) / 2) →
      v ≤ 2 * exp (log (↑(max B C) : ℝ) / 2) →
      log (u ^ ((2 : ℝ) / 3) + v ^ ((2 : ℝ) / 3)) ≤ A) →
    (∑ p ∈ support (B*C), G p * log p) ≤ A + log 3 / 2 + max 0 (log 3 + correction q)

theorem height_of_local_height (h : LocalHeightInput) : HeightInput := by
  intro B C hB hC hcop h1 h2
  exact h B C hB hC hcop h1 h2
    (fun p => g p ((B*C).factorization p) (decide (p ∣ B))) (budget (log (↑(max B C) : ℝ)))
    q_gt_one (fun _ hp => g_zero_outside hp _) (fun _ _ => local_test _ _ _)
    (finite_budget _ _) (archimedean_budget _)

theorem pair_of_local_height (h : LocalHeightInput) : PairEstimate :=
  pair_of_height (height_of_local_height h)

#print axioms pair_of_local_height

end Hickerson.Gain
