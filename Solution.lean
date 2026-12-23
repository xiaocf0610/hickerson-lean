module

public import Hickerson.Audit

public section
set_option autoImplicit false

namespace Hickerson.Registry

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
  exact Hickerson.Paper.intervals n d hd hlt hc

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
  exact Hickerson.Final.power_iff (n := n) (d := d) (e := e) (xs := xs) ⟨hd, hlt, hc⟩

theorem four :
    {(n,xs) : ℕ × List ℕ | n.factorial = (xs.map Nat.factorial).prod ∧
      xs.Pairwise (· ≥ ·) ∧ xs.headI < n - 1 ∧ ∀ a ∈ xs, 1 < a} =
    {(9,[7,3,3,2]), (10,[7,6]), (10,[7,5,3]), (16,[14,5,2])} := by
  exact Hickerson.Paper.four

theorem repeated (n e : ℕ) (xs : List ℕ) (he : 0 < e)
    (hr : n.factorial ^ e = (xs.map Nat.factorial).prod ∧
      xs.Pairwise (· ≥ ·) ∧ xs.headI < n - 1 ∧ (∀ a ∈ xs, 1 < a) ∧
      e ≤ xs.count xs.headI) :
    xs.count xs.headI = e ∧
      ((n,xs.headI) = (9,7) ∨ (n,xs.headI) = (10,7) ∨ (n,xs.headI) = (16,14)) := by
  exact Hickerson.Final.repeated (n := n) (xs := xs) he hr

theorem repeated_pairs (e n b : ℕ) (he : 0 < e) :
    (∃ xs : List ℕ, (n.factorial ^ e = (xs.map Nat.factorial).prod ∧
      xs.Pairwise (· ≥ ·) ∧ xs.headI < n - 1 ∧ (∀ a ∈ xs, 1 < a) ∧
      e ≤ xs.count xs.headI) ∧ xs.headI = b) ↔
    (n,b) = (9,7) ∨ (n,b) = (10,7) ∨ (n,b) = (16,14) := by
  exact Hickerson.Final.repeated_pairs (n := n) (b := b) he

theorem count (e : ℕ) (he : 0 < e) :
    {(n,xs) : ℕ × List ℕ | n.factorial ^ e = (xs.map Nat.factorial).prod ∧
      xs.Pairwise (· ≥ ·) ∧ xs.headI < n - 1 ∧ (∀ a ∈ xs, 1 < a) ∧
      e ≤ xs.count xs.headI}.ncard = e / 2 + e + 3 := by
  exact Hickerson.Paper.count e he

theorem erdos_373 :
    {(n,xs) : ℕ × List ℕ | n.factorial = (xs.map Nat.factorial).prod ∧
      xs.Pairwise (· ≥ ·) ∧ xs.headI < n - 1 ∧ ∀ a ∈ xs, 1 < a}.Finite := by
  exact Hickerson.Final.erdos_373

theorem maximal_solution :
    let S := {(n,xs) : ℕ × List ℕ | n.factorial = (xs.map Nat.factorial).prod ∧
      xs.Pairwise (· ≥ ·) ∧ xs.headI < n - 1 ∧ ∀ a ∈ xs, 1 < a}
    (16, [14, 5, 2]) ∈ S ∧ ∀ s ∈ S, s.fst ≤ 16 := by
  exact Hickerson.Final.maximal_solution

theorem suranyi :
    {(n,a,b) : ℕ × ℕ × ℕ | n.factorial = a.factorial * b.factorial ∧
      1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n} = {(10,7,6)} := by
  exact Hickerson.Final.suranyi

end Hickerson.Registry
