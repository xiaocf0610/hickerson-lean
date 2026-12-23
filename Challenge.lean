module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Set.Card

/-!
# Hickerson’s conjecture and powers of consecutive composite products

For the product W of a block of at least two consecutive composite integers,
a positive power factors into factorials of indices at least two precisely for
[8, 9], [8, 10] and [15, 16]. These give W = 72, 720 and 240. The first two
statements give the valuation criterion and every multiplicity. The remaining
statements concern sorted factorial identities and their restricted powers.
The source is Chufeng Xiao, *Hickerson’s conjecture and products of consecutive
composite integers*, Theorem 1.1, Table 1 and Corollaries 1.2–1.3.
-/

public section
set_option autoImplicit false

namespace Hickerson.Registry

/-- Theorem 1.1. Take the last d integers through n, starting at n − d + 1.
They are composite since the first is at least two and no member is prime.
The prime valuations of W lie in the real cone of factorial valuations exactly
when some positive power of W factors. The three possible blocks then work at
every exponent. The coefficients outside the finite support s play no role. -/
theorem intervals (n d : ℕ) (hd : 2 ≤ d) (hlt : d < n)
    (hc : ∀ k : ℕ, n - d < k → k ≤ n → ¬ k.Prime) :
    let W := n.factorial / (n-d).factorial
    let cone := ∃ s : Finset ℕ, (∀ u ∈ s, 2 ≤ u) ∧ ∃ a : ℕ → ℝ,
      (∀ u ∈ s, 0 ≤ a u) ∧ ∀ p : ℕ, p.Prime →
        (W.factorization p : ℝ) = ∑ u ∈ s, a u * (u.factorial.factorization p : ℝ)
    let power := fun e : ℕ => ∃ xs : List ℕ, (∀ u ∈ xs, 2 ≤ u) ∧
      (xs.map Nat.factorial).prod = W ^ e
    let good := (n = 9 ∧ d = 2) ∨ (n = 10 ∧ d = 3) ∨ (n = 16 ∧ d = 2)
    (cone ↔ ∃ e : ℕ, 0 < e ∧ power e) ∧ ((∃ e : ℕ, 0 < e ∧ power e) ↔ good) ∧
      (good → ∀ e : ℕ, 0 < e → power e) := by
  sorry

/-- Table 1. The five multiplicities in indices are for 2!, 3!, 4!, 5!, 6! in
that order. Lists on the left may be permuted. The exponent must be positive
on both sides. The descending factorial is the product of the d terms through n. -/
theorem power_table (n d e : ℕ) (xs : List ℕ)
    (hd : 2 ≤ d) (hlt : d < n)
    (hc : ∀ k : ℕ, n - d < k → k ≤ n → ¬ k.Prime) :
    let W := n.descFactorial d
    let indices := fun a b c f g : ℕ =>
      List.replicate g 6 ++ List.replicate f 5 ++ List.replicate c 4 ++
        List.replicate b 3 ++ List.replicate a 2
    (0 < e ∧ (∀ u ∈ xs, 2 ≤ u) ∧ (xs.map Nat.factorial).prod = W ^ e) ↔
      ((n = 9 ∧ d = 2) ∨ (n = 10 ∧ d = 3) ∨ (n = 16 ∧ d = 2)) ∧
      0 < e ∧ ∃ ys : List ℕ,
        ((W = 72 ∧ ∃ j ≤ e / 2, ys = indices (e - 2*j) (2*e - j) j 0 0) ∨
         (W = 720 ∧ ∃ j ≤ e, ys = indices 0 (e - j) 0 (e - j) j) ∨
         (W = 240 ∧ ys = indices e 0 0 e 0)) ∧ xs.Perm ys := by
  sorry

/-- Corollary 1.2. The four solutions of Hickerson’s conjecture. The sorted
list counts a product only once and permits equal indices. The head must be
at most n − 2. The empty list gives no solution under the displayed conditions. -/
theorem four :
    {(n,xs) : ℕ × List ℕ | n.factorial = (xs.map Nat.factorial).prod ∧
      xs.Pairwise (· ≥ ·) ∧ xs.headI < n - 1 ∧ ∀ a ∈ xs, 1 < a} =
    {(9,[7,3,3,2]), (10,[7,6]), (10,[7,5,3]), (16,[14,5,2])} := by
  sorry

/-- Corollary 1.3. If the largest index occurs at least e times, it occurs
exactly e times. This hypothesis is essential to the scope of the assertion. -/
theorem repeated (n e : ℕ) (xs : List ℕ) (he : 0 < e)
    (hr : n.factorial ^ e = (xs.map Nat.factorial).prod ∧
      xs.Pairwise (· ≥ ·) ∧ xs.headI < n - 1 ∧ (∀ a ∈ xs, 1 < a) ∧
      e ≤ xs.count xs.headI) :
    xs.count xs.headI = e ∧
      ((n,xs.headI) = (9,7) ∨ (n,xs.headI) = (10,7) ∨ (n,xs.headI) = (16,14)) := by
  sorry

/-- Corollary 1.3. Each of the three pairs of endpoint and largest index
occurs at every positive exponent, and the list is exhaustive. -/
theorem repeated_pairs (e n b : ℕ) (he : 0 < e) :
    (∃ xs : List ℕ, (n.factorial ^ e = (xs.map Nat.factorial).prod ∧
      xs.Pairwise (· ≥ ·) ∧ xs.headI < n - 1 ∧ (∀ a ∈ xs, 1 < a) ∧
      e ≤ xs.count xs.headI) ∧ xs.headI = b) ↔
    (n,b) = (9,7) ∨ (n,b) = (10,7) ∨ (n,b) = (16,14) := by
  sorry

/-- Corollary 1.3. The number of these sorted representations, summed over n
at fixed positive exponent e. Division in the formula is natural division. -/
theorem count (e : ℕ) (he : 0 < e) :
    {(n,xs) : ℕ × List ℕ | n.factorial ^ e = (xs.map Nat.factorial).prod ∧
      xs.Pairwise (· ≥ ·) ∧ xs.headI < n - 1 ∧ (∀ a ∈ xs, 1 < a) ∧
      e ≤ xs.count xs.headI}.ncard = e / 2 + e + 3 := by
  sorry

/-- Erdős problem 373. There are only finitely many nontrivial solutions. -/
theorem erdos_373 :
    {(n,xs) : ℕ × List ℕ | n.factorial = (xs.map Nat.factorial).prod ∧
      xs.Pairwise (· ≥ ·) ∧ xs.headI < n - 1 ∧ ∀ a ∈ xs, 1 < a}.Finite := by
  sorry

/-- Largest-solution variant of Erdős problem 373. The upper bound 16 is attained. -/
theorem maximal_solution :
    let S := {(n,xs) : ℕ × List ℕ | n.factorial = (xs.map Nat.factorial).prod ∧
      xs.Pairwise (· ≥ ·) ∧ xs.headI < n - 1 ∧ ∀ a ∈ xs, 1 < a}
    (16, [14, 5, 2]) ∈ S ∧ ∀ s ∈ S, s.fst ≤ 16 := by
  sorry

/-- Surányi’s two-factor variant in the convention b ≤ a. -/
theorem suranyi :
    {(n,a,b) : ℕ × ℕ × ℕ | n.factorial = a.factorial * b.factorial ∧
      1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n} = {(10,7,6)} := by
  sorry

end Hickerson.Registry
