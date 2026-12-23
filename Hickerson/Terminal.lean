module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
Terminal step of the classification for products of consecutive composite integers.
For an arbitrary list of factorial indices and a positive exponent, the theorem
`terminal_iff` classifies the factorizations of the six integers in Table 4.
No interval enumeration, cutoff, or global height estimate is assumed or proved here.
-/

set_option autoImplicit false

namespace Hickerson

/-- A product supported on the primes 2, 3, 5 and 7. -/

def pf (a b c d : ℕ) := 2^a * 3^b * 5^c * 7^d

theorem pf_val (a b c d p : ℕ) : (pf a b c d).factorization p =
    a * (2:ℕ).factorization p + b * (3:ℕ).factorization p +
    c * (5:ℕ).factorization p + d * (7:ℕ).factorization p := by
  simp [pf, Nat.factorization_mul, Nat.factorization_pow]

theorem pf_inj {a b c d i j k l : ℕ} :
    pf a b c d = pf i j k l ↔ a=i ∧ b=j ∧ c=k ∧ d=l := by
  constructor
  · intro he
    have f (p : ℕ) := congrArg (fun n : ℕ => n.factorization p) he
    have f2 := f 2
    have f3 := f 3
    have f5 := f 5
    have f7 := f 7
    simp only [pf_val, Nat.Prime.factorization (by decide : Nat.Prime 2),
      Nat.Prime.factorization (by decide : Nat.Prime 3),
      Nat.Prime.factorization (by decide : Nat.Prime 5),
      Nat.Prime.factorization (by decide : Nat.Prime 7), Finsupp.single_apply] at f2 f3 f5 f7
    norm_num at f2 f3 f5 f7
    exact ⟨f2,f3,f5,f7⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl

theorem pf_prod (a b c d i j k l : ℕ) :
    pf a b c d * pf i j k l = pf (a+i) (b+j) (c+k) (d+l) := by
  simp only [pf, pow_add]
  ring

theorem pf_pow (a b c d e : ℕ) :
    (pf a b c d)^e = pf (a*e) (b*e) (c*e) (d*e) := by
  simp only [pf, mul_pow, pow_mul]

def pack (a b c d f g h i j : ℕ) : ℕ :=
  (2:ℕ).factorial^a * (3:ℕ).factorial^b * (4:ℕ).factorial^c *
    (5:ℕ).factorial^d * (6:ℕ).factorial^f * (7:ℕ).factorial^g *
    (8:ℕ).factorial^h * (9:ℕ).factorial^i * (10:ℕ).factorial^j

theorem pack_pf (a b c d f g h i j : ℕ) :
    pack a b c d f g h i j = pf
      (a+b+3*c+3*d+4*f+4*g+7*h+7*i+8*j)
      (b+c+d+2*f+2*g+2*h+4*i+4*j)
      (d+f+g+h+i+2*j) (g+h+i+j) := by
  unfold pack
  rw [show (2:ℕ).factorial = pf 1 0 0 0 by decide,
      show (3:ℕ).factorial = pf 1 1 0 0 by decide,
      show (4:ℕ).factorial = pf 3 1 0 0 by decide,
      show (5:ℕ).factorial = pf 3 1 1 0 by decide,
      show (6:ℕ).factorial = pf 4 2 1 0 by decide,
      show (7:ℕ).factorial = pf 4 2 1 1 by decide,
      show (8:ℕ).factorial = pf 7 2 1 1 by decide,
      show (9:ℕ).factorial = pf 7 4 1 1 by decide,
      show (10:ℕ).factorial = pf 8 4 2 1 by decide]
  simp only [pf_pow, pf_prod, zero_mul, one_mul, zero_add, add_zero]

/-- The three families in Table 1. In the first family the free parameter
is c, the number of copies of 4!. In the second it is f, the number of 6!s. -/
def listed (w e a b c d f g h i j : ℕ) : Prop :=
  g=0 ∧ h=0 ∧ i=0 ∧ j=0 ∧
  ((w=72 ∧ 2*c ≤ e ∧ a=e-2*c ∧ b=2*e-c ∧ d=0 ∧ f=0) ∨
   (w=720 ∧ f ≤ e ∧ a=0 ∧ b=e-f ∧ c=0 ∧ d=e-f) ∨
   (w=240 ∧ a=e ∧ b=0 ∧ c=0 ∧ d=e ∧ f=0))

def candidate (w : ℕ) : Prop :=
  w=72 ∨ w=720 ∨ w=240 ∨ w=600 ∨ w=6480 ∨ w=50400

set_option maxHeartbeats 1000000 in
theorem pack_iff {w e : ℕ} (hw : candidate w) (he : 0 < e) (a b c d f g h i j : ℕ) :
    pack a b c d f g h i j = w^e ↔ listed w e a b c d f g h i j := by
  rw [pack_pf]
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show (72:ℕ)^e = (pf 3 2 0 0)^e from
        congrArg (fun t : ℕ => t^e) (show (72:ℕ) = pf 3 2 0 0 by decide), pf_pow, pf_inj]
    norm_num [listed]
    omega
  · rw [show (720:ℕ)^e = (pf 4 2 1 0)^e from
        congrArg (fun t : ℕ => t^e) (show (720:ℕ) = pf 4 2 1 0 by decide), pf_pow, pf_inj]
    norm_num [listed]
    omega
  · rw [show (240:ℕ)^e = (pf 4 1 1 0)^e from
        congrArg (fun t : ℕ => t^e) (show (240:ℕ) = pf 4 1 1 0 by decide), pf_pow, pf_inj]
    norm_num [listed]
    omega
  · rw [show (600:ℕ)^e = (pf 3 1 2 0)^e from
        congrArg (fun t : ℕ => t^e) (show (600:ℕ) = pf 3 1 2 0 by decide), pf_pow, pf_inj]
    norm_num [listed]
    omega
  · rw [show (6480:ℕ)^e = (pf 4 4 1 0)^e from
        congrArg (fun t : ℕ => t^e) (show (6480:ℕ) = pf 4 4 1 0 by decide), pf_pow, pf_inj]
    norm_num [listed]
    omega
  · rw [show (50400:ℕ)^e = (pf 5 2 2 1)^e from
        congrArg (fun t : ℕ => t^e) (show (50400:ℕ) = pf 5 2 2 1 by decide), pf_pow, pf_inj]
    norm_num [listed]
    omega

def value (xs : List ℕ) : ℕ := (xs.map Nat.factorial).prod

theorem value_cons (n : ℕ) (xs : List ℕ) :
    value (n :: xs) = n.factorial * value xs := by simp [value]

theorem term_dvd {xs : List ℕ} {n : ℕ} (hn : n ∈ xs) :
    n.factorial ∣ value xs := by
  induction xs with
  | nil => simp at hn
  | cons m ys ih =>
    rw [value_cons]
    rcases List.mem_cons.mp hn with rfl|hy
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hy) _

theorem upper_bound {xs : List ℕ} {w e : ℕ} (hw : candidate w)
    (heq : value xs = w^e) : ∀ n ∈ xs, n ≤ 10 := by
  have h11 : ¬ 11 ∣ w := by
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  intro n hn
  by_contra h
  have hd : 11 ∣ value xs :=
    dvd_trans (Nat.dvd_factorial (by decide : 0 < 11) (by omega : 11 ≤ n)) (term_dvd hn)
  rw [heq] at hd
  exact h11 ((by decide : Nat.Prime 11).dvd_of_dvd_pow hd)

set_option maxHeartbeats 1500000 in
theorem regroup {xs : List ℕ} (lo : ∀ n ∈ xs, 2 ≤ n) (hi : ∀ n ∈ xs, n ≤ 10) :
    value xs = pack (xs.count 2) (xs.count 3) (xs.count 4) (xs.count 5) (xs.count 6)
      (xs.count 7) (xs.count 8) (xs.count 9) (xs.count 10) := by
  induction xs with
  | nil => simp [value,pack]
  | cons n ys ih =>
    have h₁ := lo n (by simp)
    have h₂ := hi n (by simp)
    rw [value_cons, ih (fun k hk => lo k (by simp [hk])) (fun k hk => hi k (by simp [hk]))]
    interval_cases n <;> norm_num [List.count_cons, pack, pow_succ] <;> ring

/-- All six candidate products, all lists, and all positive exponents.
The only assumption on the list is that its indices are at least two. -/
theorem terminal_iff {xs : List ℕ} {w e : ℕ} (hw : candidate w)
    (he : 0 < e) (lo : ∀ n ∈ xs, 2 ≤ n) :
    value xs = w^e ↔ (∀ n ∈ xs, n ≤ 10) ∧
      listed w e (xs.count 2) (xs.count 3) (xs.count 4) (xs.count 5) (xs.count 6)
        (xs.count 7) (xs.count 8) (xs.count 9) (xs.count 10) := by
  constructor
  · intro h
    have hi := upper_bound hw h
    rw [regroup lo hi, pack_iff hw he] at h
    exact ⟨hi,h⟩
  · rintro ⟨hi,h⟩
    rwa [regroup lo hi, pack_iff hw he]

#print axioms terminal_iff

end Hickerson
