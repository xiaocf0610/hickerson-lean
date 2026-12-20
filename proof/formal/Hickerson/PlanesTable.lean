import Hickerson.PlanesMath

/-! The table proof rules. A row stores a pair of dyadic bounds for u!,
a certified upper bound for its scaled logarithm and two valuations.
Only the mantissas are multiplied in the transition to the next row. -/
namespace Hickerson.Planes
open Finset
set_option exponentiation.threshold 1024

variable {u p : ℕ}

def v5 (u p : ℕ) : ℕ :=
  u/p + u/p^2 + u/p^3 + u/p^4 + u/p^5

def v15 (u p : ℕ) : ℕ :=
  v5 u p + v5 (u/p^5) p + v5 (u/p^10) p

theorem v5_eq (hp : p.Prime) (hu : u < p^6) : v5 u p = val u p := by
  rw [val, Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' (by decide) hu)]
  simp [v5, sum_Ico_succ_top]

private theorem v15_eq (hp : p.Prime) (hu : u < p^16) : v15 u p = val u p := by
  rw [val, Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' (by decide) hu)]
  simp [v15, v5, sum_Ico_succ_top, Nat.div_div_eq_div_mul, ← pow_add, ← pow_succ]
  ring

structure Row (u j l z H x y : ℕ) : Prop where
  lo : l * 2^j ≤ u.factorial
  hi : u.factorial ≤ z * 2^j
  height : u.factorial ^ 1024 ≤ 2^H
  two : x = val u 2
  three : y = val u 3

theorem first : Row 1 0 1 1 0 0 0 := by
  constructor <;> simp [val]

theorem step (u j l z H x y i l' z' t s w : ℕ) (r : Row u j l z H x y)
    (hl : Nat.ble (l' * 2^i) ((u+1)*l) = true)
    (hz : Nat.ble ((u+1)*z) (z' * 2^i) = true)
    (ht : Nat.ble z' (t * 2^s) = true)
    (hw : Nat.ble (t^1024) (2^w) = true)
    (hu : Nat.blt (u+1) 65536 = true) :
    Row (u+1) (j+i) l' z' (w + (s+(j+i))*1024) (v15 (u+1) 2) (v15 (u+1) 3) := by
  simp only [Nat.ble_eq, Nat.blt_eq] at *
  have hi : (u+1).factorial ≤ z' * 2^(j+i) := by
    rw [Nat.factorial_succ, Nat.add_comm j, pow_add, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_left (u+1) r.hi).trans (by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hz)
  refine ⟨?_, hi, ?_, v15_eq Nat.prime_two hu, v15_eq Nat.prime_three (by omega)⟩
  · rw [Nat.factorial_succ, Nat.add_comm j, pow_add, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ hl).trans (by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left (u+1) r.lo)
  · have hb := hi.trans (Nat.mul_le_mul_right _ ht)
    rw [Nat.mul_assoc, ← pow_add] at hb
    apply (Nat.pow_le_pow_left hb 1024).trans
    rw [mul_pow, pow_add 2 w, pow_mul]
    exact Nat.mul_le_mul_right _ hw

theorem row_cap (M j l z H x y h d : ℕ) (r : Row (M+1) j l z H x y)
    (h₂ : Nat.blt (2^(h*d-j)) l = true) :
    2^(h*d) < (M+1).factorial := by
  simp only [Nat.blt_eq] at *
  apply lt_of_lt_of_le _ r.lo
  apply lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show h*d ≤ (h*d-j)+j by omega))
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_right h₂ (by positivity)

theorem initial (p A B : ℕ) : Plane p A B 0 1 := by
  intro u h₁ h₂
  omega

/-- Propagate a running bound. The plane can be relaxed before each step. -/
theorem extend (p A B C C' u j l z H x y : ℕ) (hp : p.Prime)
    (h : Plane p A B C u) (r : Row (u+1) j l z H x y)
    (hc : Nat.ble C C' = true)
    (hu : Nat.blt (u+1) (p^6) = true)
    (hh : Nat.ble H (A*x + B*y + C'*v5 (u+1) p) = true) :
    Plane p A B C' (u+1) := by
  simp only [Nat.ble_eq, Nat.blt_eq] at *
  intro k hk hku
  rcases Nat.eq_or_lt_of_le hku with rfl | hlt
  · rw [v5_eq hp hu, r.two, r.three] at hh
    exact r.height.trans (Nat.pow_le_pow_right (by decide) hh)
  · exact (h k hk (by omega)).trans (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _))

theorem extend23 (p A B C C' u j l z H x y : ℕ)
    (h : Plane p A B C u) (r : Row (u+1) j l z H x y)
    (hc : Nat.ble C C' = true)
    (hp : (Nat.beq p 2 || Nat.beq p 3) = true)
    (hh : Nat.ble H (A*x + B*y + C'*(if p = 2 then x else y)) = true) :
    Plane p A B C' (u+1) := by
  simp only [Nat.ble_eq, Bool.or_eq_true, Nat.beq_eq] at *
  intro k hk hku
  rcases Nat.eq_or_lt_of_le hku with rfl | hlt
  · apply r.height.trans
    apply Nat.pow_le_pow_right (by decide)
    rcases hp with rfl | rfl <;> simpa [r.two, r.three] using hh
  · exact (h k hk (by omega)).trans (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _))

end Hickerson.Planes
