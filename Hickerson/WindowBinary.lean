module

public import Hickerson.Window

@[expose] public section

/-! Integer version of the binary estimate in §3. -/
namespace Hickerson
variable {n d e w R : ℕ} {xs : List ℕ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem initial : ∀ u : Fin 64, u.val.factorial ≤
    (max 32 u.val) ^ (u.val - (Nat.digits 2 u.val).sum) := by
  decide +kernel

private theorem pow_ge_linear {k : ℕ} (hk : 16 ≤ k) : 4*k+3 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ]; omega

/-- The even factors up to u contribute at least the valuation of m! plus m. -/
private theorem even_factors {m u : ℕ} (h : 2*m ≤ u) :
    m.factorial.factorization 2 + m ≤ u.factorial.factorization 2 := by
  rw [← Nat.factorization_factorial_mul Nat.prime_two]
  exact (Nat.factorization_le_iff_dvd (2*m).factorial_ne_zero
    u.factorial_ne_zero).mpr (Nat.factorial_dvd_factorial h) 2

/-- A direct proof by halving. The last u-m factors cost at most u^(m+1).
The spare factor of u is absorbed by changing the base from m to 2m in
the inductive estimate for m!. -/
theorem binary_factorial (u : ℕ) :
    u.factorial ≤ (max 32 u) ^ u.factorial.factorization 2 := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    by_cases hu : u < 64
    · have h := Nat.sub_one_mul_factorization_factorial (n := u) Nat.prime_two
      rw [show u.factorial.factorization 2 = u - (Nat.digits 2 u).sum by omega]
      exact initial ⟨u, hu⟩
    let m := u/2
    have hm : 32 ≤ m := by omega
    have hm' : 2*m ≤ u := by omega
    have huv : 0 < u := by omega
    have hfac := ih m (by omega)
    rw [max_eq_right hm] at hfac
    rw [max_eq_right (show 32 ≤ u by omega)]
    let v := m.factorial.factorization 2
    have hv : m/2 ≤ v := by
      have h := even_factors (show 2*(m/2) ≤ m by omega)
      unfold v
      omega
    have hpow : u ≤ 2^v :=
      (show u ≤ 4*(m/2)+3 by omega).trans ((pow_ge_linear (by omega)).trans
        (Nat.pow_le_pow_right (by decide) hv))
    have htail := (u.descFactorial_le_pow (u-m)).trans
      (Nat.pow_le_pow_right huv (show u-m ≤ m+1 by omega))
    calc
      u.factorial = m.factorial * u.descFactorial (u-m) := by
        have h := Nat.factorial_mul_descFactorial (show u-m ≤ u by omega)
        rw [show u-(u-m) = m by omega] at h
        exact h.symm
      _ ≤ m^v * u^(m+1) := Nat.mul_le_mul hfac htail
      _ = m^v * u * u^m := by rw [pow_succ', mul_assoc]
      _ ≤ m^v * 2^v * u^m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
      _ = (2*m)^v * u^m := by rw [mul_comm 2 m, mul_pow]
      _ ≤ u^v * u^m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm' _)
      _ = u^(v+m) := (pow_add _ _ _).symm
      _ ≤ u^u.factorial.factorization 2 := Nat.pow_le_pow_right huv (even_factors hm')

private theorem binary_product (hR : 32 ≤ R) (hxs : ∀ u ∈ xs, u ≤ R) :
    (xs.map Nat.factorial).prod ≤ R ^ (xs.map (fun u => u.factorial.factorization 2)).sum := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul ((binary_factorial u).trans
      (Nat.pow_le_pow_left (max_le hR (hxs u (by simp))) _))
      (ih fun t ht => hxs t (List.mem_cons_of_mem _ ht))

theorem Represents.binary (hr : Represents n d e xs) (hR : 32 ≤ R)
    (hxs : ∀ u ∈ xs, u ≤ R) :
    W n d ≤ R ^ (W n d).factorization 2 := by
  have h := binary_product hR hxs
  rw [hr.2.2, ← hr.val_eq, mul_comm e, pow_mul] at h
  exact (Nat.pow_le_pow_iff_left hr.1.ne').mp h

/-- Simultaneous bounds on R and W, before taking logarithms. -/
theorem binary_bound (hc : Composite n d) (hr : Represents n d e xs)
    (hn : 64 ≤ n) (hw : n ≤ 2^w) :
    ∃ R : ℕ, 32 ≤ R ∧ R ≤ n-d ∧ R ≤ 2*d+4*w+4 ∧ W n d ≤ R^(w+d) := by
  obtain ⟨P, r, h⟩ := window hc hr
  have hgap := hc.gap
  have hcap := h.cap hc hw
  have hmax := h.gap
  have hbound := h.bounds.2
  have hd := hc.1
  have hw' : 6 ≤ w := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact hn.trans hw
  refine ⟨max 32 r, le_max_left _ _, by omega, by omega, ?_⟩
  have h₁ := hr.binary (le_max_left 32 r) (fun u hu => (h.rmax u hu).trans (le_max_right _ _))
  have h₂ := binary_val_bound (by omega : 0 < d) hc.2.1.le hw
  exact h₁.trans (Nat.pow_le_pow_right (by omega) (by omega))

end Hickerson
