import Hickerson.PlanesDefs
import Hickerson.Window

/-!
# Section 5.1 and the reversal lemma

All logarithmic inequalities are expressed as comparisons of natural powers.
The representation may have arbitrary positive multiplicity.
-/
namespace Hickerson.Planes

variable {n d e P r p a b A B C F M u x y : ℕ} {xs : List ℕ}

abbrev val (u p : ℕ) := u.factorial.factorization p

/-- Any verified upper envelope suffices, with no minimality requirement. -/
def Plane (p A B C b : ℕ) : Prop :=
  ∀ u : ℕ, 2 ≤ u → u ≤ b →
    u.factorial ^ 1024 ≤ 2 ^ (A * val u 2 + B * val u 3 + C * val u p)

private theorem sum_plane (hp : Plane p A B C b)
    (hs : ∀ u ∈ xs, 2 ≤ u ∧ u ≤ b) :
    (xs.map Nat.factorial).prod ^ 1024 ≤
    2 ^ (A * (xs.map (val · 2)).sum + B * (xs.map (val · 3)).sum +
      C * (xs.map (val · p)).sum) := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    obtain ⟨hl, hu⟩ := hs u (by simp)
    have h := Nat.mul_le_mul (hp u hl hu) (ih fun v hv => hs v (List.mem_cons_of_mem _ hv))
    rw [← pow_add] at h
    simp only [List.map_cons, List.prod_cons, mul_pow, List.sum_cons, Nat.mul_add]
    convert h using 2
    omega

theorem Plane.apply (h : Plane p A B C b) (hr : Represents n d e xs)
    (hs : ∀ u ∈ xs, u ≤ b) (hf : 2^F ≤ W n d ^ 1024) :
    F ≤ A * (W n d).factorization 2 + B * (W n d).factorization 3 +
      C * (W n d).factorization p := by
  have ht := sum_plane h (fun u hu => ⟨hr.2.1 u hu, hs u hu⟩)
  unfold val at ht
  rw [hr.2.2, ← hr.val_eq, ← hr.val_eq, ← hr.val_eq, pow_right_comm] at ht
  have h₁ := (Nat.pow_le_pow_left hf e).trans ht
  rw [← pow_mul, Nat.mul_comm F, Nat.mul_left_comm A e, Nat.mul_left_comm B e,
    Nat.mul_left_comm C e, ← Nat.mul_add, ← Nat.mul_add] at h₁
  exact Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₁) hr.1

private theorem val_monotone (p : ℕ) (h : a ≤ b) : val a p ≤ val b p :=
  (Nat.factorization_le_iff_dvd a.factorial_ne_zero b.factorial_ne_zero).mpr
    (Nat.factorial_dvd_factorial h) p

theorem val_two_ge (u : ℕ) : val u 3 ≤ val u 2 := by
  let k := max (Nat.log 3 u) (Nat.log 2 u) + 1
  unfold val
  rw [Nat.factorization_factorial Nat.prime_three (show Nat.log 3 u < k by omega),
    Nat.factorization_factorial Nat.prime_two (show Nat.log 2 u < k by omega)]
  exact Finset.sum_le_sum fun i _ =>
    Nat.div_le_div_left (Nat.pow_le_pow_left (by decide : 2 ≤ 3) i) (by positivity)

theorem val_order (hr : Represents n d e xs) :
    (W n d).factorization 3 ≤ (W n d).factorization 2 := by
  apply Nat.le_of_mul_le_mul_left _ hr.1
  rw [hr.val_eq, hr.val_eq]
  clear hr
  induction xs with
  | nil => simp
  | cons u xs ih => exact Nat.add_le_add (val_two_ge u) ih

theorem val_upper (hc : Composite n d) (hp : p.Prime) (h : n < p^(a+1)) :
    (W n d).factorization p ≤ a + val (d-1) p := by
  obtain ⟨i, hi, hslot⟩ := slot (by have := hc.1; omega) hc.2.1.le hp
  have hn := hc.2.1
  have hv : (n-i).factorization p ≤ a := by
    by_contra! hh
    have hd := (hp.pow_dvd_iff_le_factorization (show n-i ≠ 0 by omega)).mpr
      (show a+1 ≤ (n-i).factorization p by omega)
    have := Nat.le_of_dvd (by omega : 0 < n-i) hd
    omega
  exact hslot.trans (Nat.add_le_add_right hv _)

set_option exponentiation.threshold 1024 in
theorem lower_mass {l : ℕ} (hl : 2^l + d ≤ n+1) :
    2^(l*d*1024) ≤ W n d ^ 1024 := by
  rw [pow_mul, pow_mul, W_prod]
  apply Nat.pow_le_pow_left
  conv_lhs => rw [← Finset.card_range d, ← Finset.prod_const]
  exact Finset.prod_le_prod fun i hi => by have := Finset.mem_range.mp hi; omega

/-- Any prime above a proven factorial cutoff bounds the full range of indices. -/
theorem cap {h : ℕ} (hc : Composite n d) (hw : Window n d xs P r)
    (hn : n ≤ 2^h) (hp : (M+1).Prime) (hM : 2^(h*d) < (M+1).factorial) :
    r ≤ M := by
  by_contra! hlt
  have hd := (hw.support _ hp).mpr hlt
  have h₁ := Nat.factorial_le (hw.prime.2.2 _ hp hd)
  have h₂ := Nat.le_of_dvd (W_pos hc.2.1.le) hw.dvd
  rw [pow_mul] at hM
  exact hM.not_ge (h₁.trans (h₂.trans
    ((n.descFactorial_le_pow d).trans (Nat.pow_le_pow_left hn d))))

/-- When the p-adic exponent is too small, the prime b+1 cannot occur
in the factorials. This works also for b = M, without testing its valuation. -/
theorem reverse_bound (hc : Composite n d) (hr : Represents n d e xs)
    (hw : Window n d xs P r) (hm : r ≤ M)
    (hf : 2^F ≤ W n d ^ 1024) (hp : (b+1).Prime)
    (hb : M ≤ b ∨ a < val (b+1) p) (h : Plane p A B C b)
    (hlt : A * (W n d).factorization 2 + B * (W n d).factorization 3 + C*a < F) :
    a < (W n d).factorization p := by
  by_contra! hfail
  have hbr : r ≤ b := by
    rcases hb with hmb | hva
    · exact hm.trans hmb
    by_contra! hlt
    have he := hw.prime.2.2 _ hp ((hw.support _ hp).mpr hlt)
    have hv := (Nat.factorization_le_iff_dvd P.factorial_ne_zero
      (W_pos hc.2.1.le).ne').mpr hw.dvd p
    exact hva.not_ge (((val_monotone p he).trans hv).trans hfail)
  have hs := h.apply hr (fun u hu => (hw.rmax u hu).trans hbr) hf
  exact hlt.not_ge (hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left C hfail) _))

end Hickerson.Planes
