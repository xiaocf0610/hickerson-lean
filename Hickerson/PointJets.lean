module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Relative bounds for approximate derivations

Use multiplicative bounds throughout. In particular a zero derivative requires
no separate convention for its valuation. Both fields and the two error bounds
are those of OAI.NumberTheory.Beal.Jet.
-/
noncomputable section
namespace Hickerson.Point

variable {p : ℕ} [hp : Fact p.Prime]

theorem prime_real (p : ℕ) [h : Fact p.Prime] : 1 < (p : ℝ) := by
  exact_mod_cast h.out.one_lt

theorem norm_prime (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends, Padic.norm_p]

theorem norm_unit {n : ℕ} (h : p.Coprime n) : ‖(n : PadicAlgCl p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends]
  exact Padic.norm_natCast_eq_one_iff.mpr h

theorem split_cast {n : ℕ} (p : ℕ) [Fact p.Prime] :
    (n : PadicAlgCl p) = (p : PadicAlgCl p) ^ (n.factorization p) * ((ordCompl[p] n : ℕ) : PadicAlgCl p) := by
  norm_cast
  exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm

theorem norm_nat (p : ℕ) [h : Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    ‖(n : PadicAlgCl p)‖ = (p : ℝ) ^ (-(n.factorization p : ℝ)) := by
  rw [split_cast p (n := n), norm_mul, norm_unit (Nat.coprime_ordCompl h.out hn),
    mul_one, norm_pow, norm_prime, Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

structure Estimates (D : PadicAlgCl p → ℂ_[p]) : Prop where
  add (x y : PadicAlgCl p) : ‖D (x + y) - D x - D y‖ ≤ max ‖x‖ ‖y‖
  mul (x y : PadicAlgCl p) : ‖D (x * y) - x * D y - y * D x‖ ≤ ‖x‖ * ‖y‖

/-- Relative jet bound with factor K, corresponding to a loss of log_p K. -/
def Rel (D : PadicAlgCl p → ℂ_[p]) (x : PadicAlgCl p) (K : ℝ) : Prop :=
  ‖D x‖ ≤ ‖x‖ * K

private lemma combine {x y z : ℂ_[p]} {k : ℝ} (h : ‖x - y - z‖ ≤ k) (hy : ‖y‖ ≤ k)
    (hz : ‖z‖ ≤ k) : ‖x‖ ≤ k := by
  have aux {u v : ℂ_[p]} (hu : ‖u - v‖ ≤ k) (hv : ‖v‖ ≤ k) : ‖u‖ ≤ k := by
    simpa only [sub_add_cancel] using
      (PadicComplex.isNonarchimedean p (u - v) v).trans (max_le hu hv)
  exact aux (aux h hz) hy

private lemma isolate {x y z : ℂ_[p]} {k : ℝ} (h : ‖x - y - z‖ ≤ k) (hx : ‖x‖ ≤ k)
    (hy : ‖y‖ ≤ k) : ‖z‖ ≤ k := by
  apply combine (y := x) (z := -y) _ hx (by simpa using hy)
  rwa [show z - x - -y = -(x - y - z) by abel, norm_neg]

namespace Estimates

variable {D : PadicAlgCl p → ℂ_[p]} (j : Estimates D) {x y : PadicAlgCl p} {K : ℝ}
include j

theorem sum (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ K) (hDx : ‖D x‖ ≤ K) (hDy : ‖D y‖ ≤ K) :
    ‖D (x + y)‖ ≤ K :=
  combine ((j.add x y).trans (max_le hx hy)) hDx hDy

theorem diff (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ K) (hDx : ‖D x‖ ≤ K) (hDy : ‖D y‖ ≤ K) :
    ‖D (x - y)‖ ≤ K := by
  have h := j.add y (x - y)
  rw [add_sub_cancel] at h
  have hs : ‖x - y‖ ≤ K := by
    rw [sub_eq_add_neg]
    exact (PadicAlgCl.isNonarchimedean p _ _).trans (max_le hx (by simpa using hy))
  exact isolate (h.trans (max_le hy hs)) hDx hDy

theorem zero : D 0 = 0 := by
  simpa using j.add 0 0

theorem one : ‖D 1‖ ≤ 1 := by
  simpa [PadicComplex.coe_eq] using j.mul 1 1

theorem nat (n : ℕ) : ‖D n‖ ≤ 1 := by
  induction n with
  | zero => simp [j.zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact j.sum (IsUltrametricDist.norm_natCast_le_one _ _) (by simp) ih j.one

theorem integer (n : ℤ) : ‖D n‖ ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using j.nat m
  · simpa using j.diff (x := 0) (by simp)
      (IsUltrametricDist.norm_natCast_le_one _ m) (by simp [j.zero]) (j.nat m)

theorem integer_unit {n : ℤ} (h : ‖(n : PadicAlgCl p)‖ = 1) : Rel D n 1 := by
  rw [Rel, h, mul_one]
  exact j.integer n

theorem prod (hK : 1 ≤ K) (hx : Rel D x K) (hy : Rel D y K) : Rel D (x * y) K := by
  unfold Rel at *
  rw [norm_mul]
  apply combine ((j.mul x y).trans (le_mul_of_one_le_right (by positivity) hK))
  · rw [norm_mul, PadicComplex.norm_extends, mul_assoc]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  · rw [norm_mul, PadicComplex.norm_extends, mul_comm ‖x‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

theorem quot (hK : 1 ≤ K) (hy0 : y ≠ 0) (hx : Rel D x K) (hy : Rel D y K) :
    Rel D (x / y) K := by
  unfold Rel at *
  have hy' := norm_pos_iff.mpr hy0
  have h := j.mul (x / y) y
  rw [div_mul_cancel₀ _ hy0, norm_div, div_mul_cancel₀ _ hy'.ne'] at h
  have hh : ‖(y : ℂ_[p]) * D (x / y)‖ ≤ ‖x‖ * K := by
    apply isolate (h.trans (le_mul_of_one_le_right (norm_nonneg _) hK)) hx
    rw [norm_mul, PadicComplex.norm_extends, norm_div]
    exact (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ ‖x‖ / ‖y‖)).trans_eq
      (by rw [← mul_assoc, div_mul_cancel₀ _ hy'.ne'])
  rw [norm_mul, PadicComplex.norm_extends] at hh
  rw [norm_div, div_mul_eq_mul_div, le_div_iff₀ hy', mul_comm]
  exact hh

theorem pow (hK : 1 ≤ K) (hx : Rel D x K) (m : ℕ) : Rel D (x ^ m) K := by
  induction m with
  | zero => simpa [Rel] using j.one.trans hK
  | succ m ih =>
    rw [pow_succ]
    exact j.prod hK ih hx

theorem nat_rel {n : ℕ} (hn : n ≠ 0) : Rel D n p := by
  have h : 1 ≤ (p : ℝ) := (prime_real p).le
  rw [split_cast p (n := n)]
  apply j.prod h (j.pow h _ _)
  · unfold Rel
    rw [norm_unit (Nat.coprime_ordCompl hp.out hn), one_mul]
    exact (j.nat _).trans h
  · unfold Rel
    rw [norm_prime, inv_mul_cancel₀ (by linarith : (p : ℝ) ≠ 0)]
    exact j.nat p

theorem neg_rel (hK : 1 ≤ K) (hx : Rel D x K) : Rel D (-x) K := by
  have hneg : ‖D (-1)‖ ≤ 1 := by simpa using j.integer (-1)
  have hm : Rel D (-1) K := by simpa [Rel] using hneg.trans hK
  simpa using j.prod hK hm hx

theorem integer_rel {n : ℤ} (hn : n ≠ 0) : Rel D n p := by
  have hm := j.nat_rel (Int.natAbs_ne_zero.mpr hn)
  rcases Int.natAbs_eq n with h | h
  · rw [h, Int.cast_natCast]
    exact hm
  · rw [h, Int.cast_neg, Int.cast_natCast]
    exact j.neg_rel (prime_real p).le hm

/-- Dividing the product rule for x² by 2x costs one factor of ‖2‖⁻¹. -/
theorem root (hK : 1 ≤ K) (hx0 : x ≠ 0) (hx : Rel D (x^2) K) :
    Rel D x (K / ‖(2 : PadicAlgCl p)‖) := by
  rw [sq] at hx
  unfold Rel at *
  have h := j.mul x x
  rw [← sub_add_eq_sub_sub, ← two_mul] at h
  rw [norm_mul] at hx
  have hh : ‖2 * ((x : ℂ_[p]) * D x)‖ ≤ ‖x‖ * ‖x‖ * K := by
    apply isolate (y := 0) (x := D (x * x)) _ hx (by rw [norm_zero]; exact (norm_nonneg _).trans hx)
    rw [sub_zero]
    exact h.trans (le_mul_of_one_le_right (by positivity) hK)
  have h2 : ‖(2 : ℂ_[p])‖ = ‖(2 : PadicAlgCl p)‖ := by
    simpa only [PadicComplex.coe_eq, map_ofNat] using PadicComplex.norm_extends p (2 : PadicAlgCl p)
  rw [norm_mul, h2, norm_mul, PadicComplex.norm_extends] at hh
  rw [← mul_div_assoc, le_div_iff₀ (norm_pos_iff.mpr (by norm_num : (2 : PadicAlgCl p) ≠ 0))]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx0)
  convert hh using 1 <;> ring

end Estimates
end Hickerson.Point
