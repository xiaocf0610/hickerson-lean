module

public import Hickerson.IntervalWeights

@[expose] public section

/-!
# From the pair estimate to a whole interval (Lemma 3.2)

Each vertex carries its own prime weights. On the long side of the
triangle a common factor of two may be cancelled. The endpoint with
smaller binary exponent can pay the full remaining binary weight.
-/

noncomputable section
namespace Hickerson
namespace Interval
open Finset

/-- A common factor of exponent at most one may be removed on an edge.
If one endpoint had exponent one, its weight alone covers the new cost. -/
private theorem edge_weight (a b c : ℕ) (hc : c ≤ 1) :
    E (a+b) ≤ E (c+a) + E (c+b) := by
  by_cases hz : c+a = 0
  · rw [show a+b = c+b by omega]
    exact le_add_of_nonneg_left (weight_nonneg _)
  by_cases h : c ≤ b
  · exact (weight_antitone (by omega) (by omega : c+a ≤ a+b)).trans
      (le_add_of_nonneg_right (weight_nonneg _))
  rw [show c+b = 1 by omega]
  exact (weight_le_one _).trans (le_add_of_nonneg_left (weight_nonneg _))

private theorem edge_V {x y g : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hg : g = 1 ∨ g = 2) :
    V (x*y) ≤ V (g*x) + V (g*y) := by
  have hg' : g ≠ 0 := by omega
  have hx' := mul_ne_zero hg' hx.ne'
  have hy' := mul_ne_zero hg' hy.ne'
  let s := (g*x).primeFactors ∪ (g*y).primeFactors
  have hl : (g*x).primeFactors ⊆ s := subset_union_left
  have hr : (g*y).primeFactors ⊆ s := subset_union_right
  have hxy : (x*y).primeFactors ⊆ s := by
    rw [Nat.primeFactors_mul hx.ne' hy.ne']
    exact union_subset ((Nat.primeFactors_mono (dvd_mul_left x g) hx').trans hl)
      ((Nat.primeFactors_mono (dvd_mul_left y g) hy').trans hr)
  rw [V_on hxy, V_on hl, V_on hr, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have hc : g.factorization p ≤ 1 := by
    rcases hg with rfl | rfl
    · simp
    rw [Nat.prime_two.factorization, Finsupp.single_apply]
    split <;> decide
  rw [Nat.factorization_mul hx.ne' hy.ne', Nat.factorization_mul hg' hx.ne',
    Nat.factorization_mul hg' hy.ne', Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (edge_weight _ _ _ hc) (Real.log_natCast_nonneg _)

/-- The constant 6 on an edge is allocated equally to its endpoints. -/
private def excess (x : ℕ) : ℝ := 0.069 * Real.log (x : ℝ) - V x - 3

private theorem scaled_pair (H : PairEstimate) {x y g : ℕ} (hx : 0 < x)
    (hy : 0 < y) (hc : x.Coprime y) (hl : 1 ≤ Nat.dist x y) (hu : Nat.dist x y ≤ 2)
    (hg : g = 1 ∨ g = 2) :
    excess (g*x) + excess (g*y) < 2 * 0.069 * Real.log (g : ℝ) := by
  have h := H x y hx hy hc hl hu
  have hx' : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hy' : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  have hg' : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_mul, Real.log_mul hx' hy'] at h
  unfold excess
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul hg' hx', Real.log_mul hg' hy']
  linarith only [h, edge_V hx hy hg]

private theorem adjacent (H : PairEstimate) {x y : ℕ} (hx : 0 < x) (hy : y = x+1) :
    excess x + excess y < 0 := by
  subst y
  have hc : x.Coprime (x+1) := by rw [Nat.coprime_self_add_right]; simp
  simpa using scaled_pair H hx (Nat.succ_pos x) hc
    (by unfold Nat.dist; omega) (by unfold Nat.dist; omega) (Or.inl rfl : 1 = 1 ∨ 1 = 2)

/-- Only the long edge may incur a correction. It is strictly below 2
before multiplication by the triangle's half weight. -/
private theorem long_edge (H : PairEstimate) {x y : ℕ} (hx : 0 < x) (hy : y = x+2) :
    excess x + excess y < 2 := by
  subst y
  by_cases he : 2 ∣ x
  · obtain ⟨k, rfl⟩ := he
    have hc : k.Coprime (k+1) := by rw [Nat.coprime_self_add_right]; simp
    have h := scaled_pair H (show 0 < k by omega) (Nat.succ_pos k) hc
      (by unfold Nat.dist; omega) (by unfold Nat.dist; omega) (Or.inr rfl : 2 = 1 ∨ 2 = 2)
    rw [show 2*k+2 = 2*(k+1) by omega]
    refine h.trans ?_
    rw [Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hc : x.Coprime (x+2) := by
    rw [Nat.coprime_self_add_right]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr he).symm
  have h := scaled_pair H hx (show 0 < x+2 by omega) hc
    (by unfold Nat.dist; omega) (by unfold Nat.dist; omega) (Or.inl rfl : 1 = 1 ∨ 1 = 2)
  simp only [one_mul, Nat.cast_one, Real.log_one, mul_zero] at h
  exact h.trans (by norm_num)

/-- Add three edges and divide by two, so each vertex occurs once. -/
private theorem triangle (H : PairEstimate) {x y z : ℕ} (hx : 0 < x)
    (hy : y = x+1) (hz : z = y+1) :
    excess x + excess y + excess z < 1 := by
  linarith only [adjacent H hx hy, adjacent H (by omega : 0 < y) hz,
    long_edge H hx (by omega : z = x+2)]

private theorem pair_sum (H : PairEstimate) {n : ℕ} (hn : 2 ≤ n) :
    ∑ i ∈ range 2, excess (n-i) < 0 := by
  rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add, add_comm]
  exact adjacent H (by omega) (by omega)

private theorem excess_sum (H : PairEstimate) {n d : ℕ} (hd : 2 ≤ d) (hn : d ≤ n) :
    ∑ i ∈ range d, excess (n-i) < 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k+2 := ⟨d-2, by omega⟩
  clear hd
  induction k using Nat.twoStepInduction with
  | zero => exact (pair_sum H hn).trans zero_lt_one
  | one =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
    linarith only [triangle H (by omega : 0 < n-2) (by omega : n-1 = n-2+1)
      (by omega : n-0 = n-1+1)]
  | more k ih _ =>
    rw [sum_range_succ, sum_range_succ]
    have hpair := adjacent H (by omega : 0 < n-(k+2+1)) (by omega : n-(k+2) = n-(k+2+1)+1)
    linarith only [ih (by omega), hpair]

private theorem excess_eq {n d : ℕ} (hn : d ≤ n) :
    ∑ i ∈ range d, excess (n-i) =
      0.069 * Real.log (W n d) - ∑ i ∈ range d, V (n-i) - 3*d := by
  have h (i : ℕ) (hi : i ∈ range d) : ((n-i : ℕ) : ℝ) ≠ 0 := by
    have := mem_range.mp hi
    exact Nat.cast_ne_zero.mpr (by omega)
  simp only [excess, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  rw [W_prod, Nat.cast_prod, Real.log_prod h, mul_comm (d : ℝ)]

end Interval

/-- Lemma 3.2. The triangle correction is absent at length two. -/
theorem interval_bound {n d P : ℕ} (H : PairEstimate) (hc : Composite n d)
    (hp : LargestPrime (W n d) P) (hd : P.factorial ∣ W n d) :
    0.069 * Real.log (W n d) < F P + 1.472 * Real.log (d-1).factorial + 3*d + 1 ∧
    (d=2 → 0.069 * Real.log (W n d) < F P + 6) := by
  have hn := hc.2.1.le
  have hv := Interval.vertex_sum (le_trans (by decide : 1 ≤ 2) hc.1) hn hp hd
  constructor
  · have h := Interval.excess_sum H hc.1 hn
    rw [Interval.excess_eq hn] at h
    linarith only [h, hv]
  · rintro rfl
    have h := Interval.pair_sum H hn
    rw [Interval.excess_eq hn] at h
    norm_num at h hv
    linarith only [h, hv]

end Hickerson
end
