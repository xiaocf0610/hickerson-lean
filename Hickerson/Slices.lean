module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Basic

@[expose] public section

/-!
## The right-endpoint criterion of Section 5

The computational proof in PlanesSweep checks rectangles directly. Here we
also justify the manuscript's rule for obtaining the rectangles by a sweep.
The number of alternative tests for each power can be arbitrary.
-/
namespace Hickerson.Sweep

/-- The half-plane test A x + B y ≤ F - 1 - C a is written without truncation. -/
structure Test where
  A : ℕ
  B : ℕ
  C : ℕ
  a : ℕ

def Test.holds (t : Test) (F x y : ℕ) : Prop :=
  t.A * x + t.B * y + t.C * t.a < F

structure Certificate where
  left : ℕ
  bottom : ℕ
  tests : List (List Test)

def Certified (j : Certificate) (F x y : ℕ) : Prop :=
  j.left ≤ x ∧ j.bottom ≤ y ∧
    ∀ alternatives ∈ j.tests, ∃ t ∈ alternatives, t.holds F x y

def Required (F X Y D c₂ c₃ x y : ℕ) : Prop :=
  1 ≤ x ∧ x ≤ X ∧ y ≤ x ∧ y ≤ Y ∧ F ≤ c₂*x ∧ F ≤ D*x + c₃*y

/-- The predecessor of a left endpoint, or the predecessor of X+1. -/
def Last (jobs : List Certificate) (X x : ℕ) : Prop :=
  1 ≤ x ∧ x ≤ X ∧ (x = X ∨ ∃ j ∈ jobs, j.left = x + 1)

theorem shrinks {j : Certificate} {F x y u v : ℕ}
    (hj : Certified j F u v) (hx : j.left ≤ x) (hy : j.bottom ≤ y)
    (hxu : x ≤ u) (hyv : y ≤ v) : Certified j F x y := by
  refine ⟨hx,hy,?_⟩
  intro ts hts
  obtain ⟨t,ht,hok⟩ := hj.2.2 ts hts
  refine ⟨t,ht,lt_of_le_of_lt ?_ hok⟩
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ hxu)
    (Nat.mul_le_mul_left _ hyv)) _

/-- Lemma 5.2. Checking only the last integer of each part is sufficient. -/
theorem slices (jobs : List Certificate) (F X Y D c₂ c₃ : ℕ) :
    (∀ x y, Required F X Y D c₂ c₃ x y → ∃ j ∈ jobs, Certified j F x y) ↔
    (∀ r y, Last jobs X r → Required F X Y D c₂ c₃ r y →
      ∃ j ∈ jobs, Certified j F r y) := by
  classical
  refine ⟨fun h r y _ => h r y, ?_⟩
  rintro h x y ⟨hx,hX,hy,hY,h₂,h₃⟩
  have ex : ∃ r, x ≤ r ∧ Last jobs X r :=
    ⟨X,hX,Nat.le_trans hx hX,le_rfl,.inl rfl⟩
  let r := Nat.find ex
  obtain ⟨hxr,hr⟩ : x ≤ r ∧ Last jobs X r := Nat.find_spec ex
  have req : Required F X Y D c₂ c₃ r y :=
    ⟨Nat.le_trans hx hxr,hr.2.1,Nat.le_trans hy hxr,hY,Nat.le_trans h₂ (Nat.mul_le_mul_left _ hxr),
      Nat.le_trans h₃ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hxr) _)⟩
  obtain ⟨j,hj,hok⟩ := h r y hr req
  refine ⟨j,hj,shrinks hok ?_ hok.2.1 hxr le_rfl⟩
  apply Nat.le_of_not_gt
  intro hlt
  have hupper := Nat.le_trans hok.1 hr.2.1
  have alt : x ≤ j.left - 1 ∧ Last jobs X (j.left - 1) :=
    ⟨by omega, by omega, by omega, .inr ⟨j,hj,by omega⟩⟩
  have hmin : r ≤ j.left - 1 := Nat.find_min' ex alt
  have := hok.1
  omega

#print axioms slices

end Hickerson.Sweep
