module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-! Basic objects shared by the proof of the interval classification. -/
namespace Hickerson

def W (n d : ℕ) : ℕ := n.descFactorial d

def Composite (n d : ℕ) : Prop :=
  2 ≤ d ∧ d < n ∧ ∀ k : ℕ, n - d < k → k ≤ n → ¬ k.Prime

def Represents (n d e : ℕ) (xs : List ℕ) : Prop :=
  0 < e ∧ (∀ u ∈ xs, 2 ≤ u) ∧ (xs.map Nat.factorial).prod = W n d ^ e

def Good (n d : ℕ) : Prop :=
  (n = 9 ∧ d = 2) ∨ (n = 10 ∧ d = 3) ∨ (n = 16 ∧ d = 2)

def Classification : Prop :=
  ∀ (n d e : ℕ) (xs : List ℕ), Composite n d → Represents n d e xs → Good n d

def LargestPrime (n P : ℕ) : Prop :=
  P.Prime ∧ P ∣ n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ P

def cost : ℕ → ℕ
  | 0 => 0
  | 1 => 736
  | 2 => 472
  | 3 => 400
  | 4 => 328
  | 5 => 270
  | 6 => 230
  | 7 => 199
  | 8 => 173
  | 9 => 154
  | _ => 138

noncomputable def E (k : ℕ) : ℝ := (cost k : ℝ) / 1000

end Hickerson
