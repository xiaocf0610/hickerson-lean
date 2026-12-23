module

public import Hickerson.ValVector
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
## The real cone and powers

A linear functional over ℚ can preserve positivity at an arbitrary finite
set of real numbers. Its values can then be scaled into ℕ at those points.
The construction works simultaneously at every prime and does not need
an a priori bound on the rows of the valuation matrix.
-/
namespace Hickerson
open Finset
noncomputable section

/-- The support is a finite set of factorial indices. Only the values of
the coefficient function on the support enter the equations. -/
def InCone (n d : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ u ∈ s, 2 ≤ u) ∧ ∃ a : ℕ → ℝ, (∀ u ∈ s, 0 ≤ a u) ∧
    ∀ p : ℕ, p.Prime →
      ((W n d).factorization p : ℝ) = ∑ u ∈ s, a u * (u.factorial.factorization p : ℝ)

private lemma positive_functional (s : Finset ℝ) (hs : ∀ x ∈ s, 0 < x) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ s, 0 < f x := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℚ ℝ
  let b : Module.Basis ι ℚ ℝ := Module.Free.chooseBasis ℚ ℝ
  let ev (x : ℝ) (y : ι → ℝ) : ℝ :=
    ∑ i ∈ (b.repr x).support, (b.repr x i : ℝ) * y i
  have cont (x : ℝ) : Continuous (ev x) := by
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
  have evb (x : ℝ) : ev x b = x := by
    simpa only [ev, Finsupp.linearCombination_apply, Finsupp.sum, Rat.smul_def, Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one] using b.linearCombination_repr x
  let U : Set (ι → ℝ) := ⋂ x ∈ s, {y | 0 < ev x y}
  have hU : IsOpen U :=
    isOpen_biInter_finset fun x _ => isOpen_lt continuous_const (cont x)
  have hb : (⇑b) ∈ U := by
    apply Set.mem_iInter₂.mpr
    intro x hx
    change 0 < ev x b
    rw [evb]
    exact hs x hx
  have dense : DenseRange (Pi.map (fun (_ : ι) => fun x : ℚ => (x : ℝ))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨v, hv⟩ := dense.exists_mem_open hU ⟨_, hb⟩
  refine ⟨b.constr ℚ v, ?_⟩
  intro x hx
  have hh := Set.mem_iInter₂.mp hv x hx
  change 0 < ev x (Pi.map _ v) at hh
  apply (Rat.cast_pos (K := ℝ)).mp
  simpa [Module.Basis.constr_apply, Finsupp.sum, ev, Pi.map, Rat.cast_sum] using hh

private lemma scale_denominators (s : Finset ℝ) (f : ℝ →ₗ[ℚ] ℚ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∃ g : ℝ →ₗ[ℚ] ℚ, (∀ x ∈ s, ∃ m : ℕ, g x = m) ∧
      (∀ x, 0 < f x → 0 < g x) := by
  let D := ∏ x ∈ s, (f x).den
  have hD : 0 < D := prod_pos (fun x _ => (f x).den_pos)
  refine ⟨(D : ℚ) • f, ?_, ?_⟩
  · intro x hx
    have hd : (f x).den ∣ D := dvd_prod_of_mem (fun y => (f y).den) hx
    obtain ⟨k, hk⟩ := hd
    have hn : 0 ≤ (f x).num := Rat.num_nonneg.mpr (hf x hx)
    refine ⟨(f x).num.toNat * k, ?_⟩
    change (D : ℚ) * f x = _
    rw [hk, Nat.cast_mul, Nat.cast_mul, mul_right_comm, mul_comm _ (f x), Rat.mul_den_eq_num]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hn).symm
  · intro x hx
    exact mul_pos (Nat.cast_pos.mpr hD) hx

private theorem cone_scaling (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ u ∈ s, 0 ≤ a u) :
    ∃ (g : ℝ →ₗ[ℚ] ℚ) (e : ℕ) (m : ℕ → ℕ),
      0 < e ∧ g 1 = e ∧ ∀ u ∈ s, g (a u) = m u := by
  classical
  let t := insert (1:ℝ) (s.image a)
  have ht (x) (hx : x ∈ t) : 0 ≤ x := by
    rcases mem_insert.mp hx with rfl|h
    · norm_num
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact ha u hu
  obtain ⟨f, hf⟩ := positive_functional (t.filter (0 < ·)) fun _ hx => (mem_filter.mp hx).2
  have nonneg (x) (hx : x ∈ t) : 0 ≤ f x := by
    rcases (ht x hx).eq_or_lt with h|h
    · rw [← h, map_zero]
    · exact (hf x (mem_filter.mpr ⟨hx,h⟩)).le
  obtain ⟨g, hg, hp⟩ := scale_denominators t f nonneg
  obtain ⟨e, he⟩ := hg 1 (mem_insert_self ..)
  have hepos := hp 1 (hf 1 (mem_filter.mpr ⟨mem_insert_self .., one_pos⟩))
  rw [he] at hepos
  refine ⟨g, e, fun u => ((g (a u)).num).toNat, Nat.cast_pos.mp hepos, he, ?_⟩
  intro u hu
  obtain ⟨z,hz⟩ := hg (a u) (mem_insert_of_mem (mem_image_of_mem a hu))
  simp [hz]

theorem cone_to_power {n d : ℕ} (hc : Composite n d) (h : InCone n d) :
    ∃ (e : ℕ) (xs : List ℕ), Represents n d e xs := by
  obtain ⟨s, hs, a, ha, hval⟩ := h
  obtain ⟨g,e,m,he,h1,hm⟩ := cone_scaling s a ha
  refine ⟨e, mults_to_list hc he s hs m ?_⟩
  intro p hp
  have hh := congrArg g (hval p hp)
  have mul_nat (x : ℝ) (k : ℕ) : g (x * k) = g x * k := by
    simpa [nsmul_eq_mul, mul_comm] using map_nsmul g k x
  have gn (k : ℕ) : g k = (e : ℚ) * k := by simpa [h1] using mul_nat 1 k
  rw [gn, map_sum] at hh
  simp_rw [mul_nat] at hh
  have hq : (e : ℚ) * ((W n d).factorization p : ℚ) =
      ∑ u ∈ s, (m u : ℚ) * (u.factorial.factorization p : ℚ) :=
    hh.trans (sum_congr rfl (fun u hu => by rw [hm u hu]))
  exact_mod_cast hq

theorem power_to_cone {n d e : ℕ} {xs : List ℕ} (hc : Composite n d)
    (hr : Represents n d e xs) : InCone n d := by
  obtain ⟨s,hs,m,hm⟩ := list_to_mults hc hr
  refine ⟨s,hs,fun u => (m u : ℝ) / e, fun u _ => by positivity, ?_⟩
  intro p hp
  have h : (e : ℝ) * ((W n d).factorization p : ℝ) =
      ∑ u ∈ s, (m u : ℝ) * (u.factorial.factorization p : ℝ) := by
    exact_mod_cast hm p hp
  simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← h, ← div_eq_mul_inv]
  exact (mul_div_cancel_left₀ _ (by exact_mod_cast hr.1.ne' : (e : ℝ) ≠ 0)).symm

end
end Hickerson
