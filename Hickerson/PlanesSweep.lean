module

public import Hickerson.PlanesTable

@[expose] public section

/-!
# Checking a cover by rectangles

The left endpoints certify the tests at 2 and 3. The upper right corner
certifies all other tests. A sequence of horizontal strips is checked
within each vertical slice. Empty slices need only the two region bounds.
-/
namespace Hickerson.Planes

abbrev Job := List (ℕ × ℕ)

structure Band where
  d : ℕ
  F : ℕ
  M : ℕ
  X : ℕ
  Y : ℕ
  c₂ : ℕ
  c₃ : ℕ
  jobs : List Job

structure Spot (D : Band) (n x y : ℕ) : Prop where
  hx : x ≤ D.X
  hy : y ≤ D.Y
  hyx : y ≤ x
  low₂ : D.F ≤ D.c₂ * x
  low₃ : D.F ≤ 1024*x + D.c₃*y
  force : ∀ p a A B C b : ℕ, (b+1).Prime →
    (D.M ≤ b ∨ a < val (b+1) p) → Plane p A B C b →
    A*x + B*y + C*a < D.F → a < (W n D.d).factorization p
  two : x = (W n D.d).factorization 2
  three : y = (W n D.d).factorization 3
  hc : Composite n D.d
  hd : D.d ≤ 19

def Fits (D : Band) (n : ℕ) (mods : Job) : Prop :=
  ∀ pe ∈ mods, n % (pe.1 ^ pe.2) < D.d

def Covered (D : Band) (n : ℕ) : Prop :=
  ∃ mods ∈ D.jobs, Fits D n mods

def Rect (D : Band) (l r s t : ℕ) (mods : Job) : Prop :=
  ∀ n x y : ℕ, Spot D n x y → l ≤ x → x ≤ r → s ≤ y → y ≤ t → Fits D n mods

def Rows (D : Band) (l r s : ℕ) : Prop :=
  ∀ n x y : ℕ, Spot D n x y → l ≤ x → x ≤ r → s ≤ y → Covered D n

def Slices (D : Band) (l : ℕ) : Prop :=
  ∀ n x y : ℕ, Spot D n x y → l ≤ x → Covered D n

theorem nil (D : Band) (l r s t : ℕ) : Rect D l r s t [] := by
  intro _ _ _ _ _ _ _ _ _ h
  cases h

private theorem cons {D : Band} {n x y p k : ℕ} {mods : Job}
    (h : Spot D n x y) (hp : p.Prime)
    (hv : k + v5 (D.d-1) p ≤ (W n D.d).factorization p) (hs : Fits D n mods) :
    Fits D n ((p,k)::mods) := by
  have hsmall := h.hd
  have hp6 := Nat.pow_le_pow_left hp.two_le 6
  rw [v5_eq hp (by omega)] at hv
  have hd := h.hc.1
  have hr := residue (by omega : 0 < D.d) h.hc.2.1.le hp hv
  rw [Nat.add_sub_cancel] at hr
  intro pe hmem
  rcases List.mem_cons.mp hmem with rfl | hin
  · exact hr
  · exact hs pe hin

theorem two (D : Band) (l r s t k : ℕ) (mods : Job) (hs : Rect D l r s t mods)
    (h₂ : Nat.ble (k + v5 (D.d-1) 2) l = true) : Rect D l r s t ((2,k)::mods) := by
  intro n x y h hl hr h' ht
  apply cons h Nat.prime_two _ (hs n x y h hl hr h' ht)
  rw [← h.two]
  exact (Nat.le_of_ble_eq_true h₂).trans hl

theorem three (D : Band) (l r s t k : ℕ) (mods : Job) (hs : Rect D l r s t mods)
    (h₃ : Nat.ble (k + v5 (D.d-1) 3) s = true) : Rect D l r s t ((3,k)::mods) := by
  intro n x y h hl hr h' ht
  apply cons h Nat.prime_three _ (hs n x y h hl hr h' ht)
  rw [← h.three]
  exact (Nat.le_of_ble_eq_true h₃).trans h'

theorem other (D : Band) (l r s t p k A B C b : ℕ) (mods : Job)
    (hs : Rect D l r s t mods) (hp : p.Prime) (hb : (b+1).Prime)
    (he : Plane p A B C b)
    (h₁ : (Nat.ble D.M b || (Nat.blt (b+1) (p^6) &&
      Nat.blt (k + v5 (D.d-1) p - 1) (v5 (b+1) p))) = true)
    (h₂ : Nat.blt (A*r+B*t+C*(k + v5 (D.d-1) p - 1)) D.F = true) :
    Rect D l r s t ((p,k)::mods) := by
  intro n x y h hl hr h' ht
  apply cons h hp _ (hs n x y h hl hr h' ht)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h₁ h₂
  have hcut : D.M ≤ b ∨ k + v5 (D.d-1) p - 1 < val (b+1) p := by
    rcases h₁ with h₁ | ⟨hu, hv⟩
    · exact .inl h₁
    · exact .inr (by rwa [v5_eq hp hu] at hv)
  have hxy := Nat.add_le_add (Nat.mul_le_mul_left A hr) (Nat.mul_le_mul_left B ht)
  have hv := h.force p _ A B C b hb hcut he ((Nat.add_le_add_right hxy _).trans_lt h₂)
  omega

theorem endRows (D : Band) (l r s : ℕ)
    (h : (Nat.blt r s || Nat.blt D.Y s) = true) : Rows D l r s := by
  intro n x y pt _ hr hs
  simp only [Bool.or_eq_true, Nat.blt_eq] at h
  have := pt.hyx
  have := pt.hy
  omega

theorem row (D : Band) (l r s t : ℕ) (mods : Job)
    (hm : mods ∈ D.jobs) (h : Rect D l r s t mods) (hs : Rows D l r (t+1)) :
    Rows D l r s := by
  intro n x y pt hl hr hy
  rcases le_or_gt y t with ht | ht
  · exact ⟨mods, hm, h n x y pt hl hr hy ht⟩
  · exact hs n x y pt hl hr ht

theorem endSlices (D : Band) : Slices D (D.X+1) := by
  intro n x y h hx
  exact False.elim (Nat.not_succ_le_self D.X (hx.trans h.hx))

theorem slice (D : Band) (l r s : ℕ) (h : Rows D l r s) (hs : Slices D (r+1))
    (hb : (Nat.blt (D.c₂*r) D.F || Nat.beq s 0 ||
        Nat.blt (1024*r + D.c₃*(s-1)) D.F) = true) :
    Slices D l := by
  intro n x y pt hl
  rcases le_or_gt x r with hr | hr
  · apply h n x y pt hl hr
    simp only [Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at hb
    rcases hb with (h₂ | h₀) | h₃
    · exact False.elim (h₂.not_ge (pt.low₂.trans (Nat.mul_le_mul_left _ hr)))
    · omega
    · by_contra! hlt
      exact h₃.not_ge (pt.low₃.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hr)
        (Nat.mul_le_mul_left _ (by omega))))
  · exact hs n x y pt hr

theorem finish (d L H M l h g c₂ c₃ : ℕ) (jobs : List Job)
    (hd : Nat.ble d 19 = true)
    (hl : Nat.ble (2^l+d) (L+1) = true)
    (h₂ : Nat.blt H (2^h) = true)
    (h₃ : Nat.blt H (3^(g+1)) = true)
    (hh : Nat.ble 1 h = true)
    (hp : (M+1).Prime)
    (hM : 2^(h*d) < (M+1).factorial)
    (e₂ : Plane 2 0 0 c₂ M) (e₃ : Plane 3 1024 0 c₃ M)
    (cover : Slices ⟨d,l*d*1024,M,h-1+v5 (d-1) 2,g+v5 (d-1) 3,c₂,c₃,jobs⟩ 1) :
    BandCover d L H M jobs := by
  simp only [Nat.ble_eq, Nat.blt_eq] at hd hl h₂ h₃ hh
  intro n e xs hc hr hL hH
  obtain ⟨P,r,hw⟩ := window hc hr
  have hm := cap hc hw (hH.trans h₂.le) hp hM
  have hf := lower_mass (hl.trans (Nat.succ_le_succ hL))
  have hu := fun u hu => (hw.rmax u hu).trans hm
  have hx := val_upper (a := h-1) hc Nat.prime_two (by
    rw [Nat.sub_add_cancel hh]; exact hH.trans_lt h₂)
  have hy := val_upper hc Nat.prime_three (hH.trans_lt h₃)
  have hv := Nat.prime_two.factorization_pos_of_dvd (W_pos hc.2.1.le).ne'
    ((hw.support 2 Nat.prime_two).mpr (hr.2.1 r hw.rmem))
  have hspot : Spot ⟨d,l*d*1024,M,h-1+v5 (d-1) 2,g+v5 (d-1) 3,c₂,c₃,jobs⟩ n
      ((W n d).factorization 2) ((W n d).factorization 3) := by
    refine ⟨?_, ?_, val_order hr, ?_, ?_, ?_, rfl, rfl, hc, hd⟩
    · dsimp only
      rwa [v5_eq Nat.prime_two (by omega)]
    · dsimp only
      rwa [v5_eq Nat.prime_three (by omega)]
    · simpa using e₂.apply hr hu hf
    · simpa using e₃.apply hr hu hf
    · intro p a A B C b
      exact reverse_bound hc hr hw hm hf
  obtain ⟨mods,hmem,hfit⟩ := cover n _ _ hspot hv
  exact ⟨mods,hmem,fun p hp h => ((hw.support p hp).mp h).trans hm,hfit⟩

end Hickerson.Planes
