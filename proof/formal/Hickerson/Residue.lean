import Hickerson.Defs
import Hickerson.ResidueCore
import Mathlib.Data.Nat.ModEq

/-!
Kernel checker for one residue job in Section 5.

The external certificate supplies only mixed-radix digits for the CRT weights
and divisors of the interval products for the actual hits. In particular, no
list of hits, and no ordering or completeness assertion, is trusted.

For each modulus q the reconstructed coefficient c satisfies Q ∣ c*q, and
the coefficients sum to one modulo Q. These two tests suffice even if the
moduli are not known to be coprime. Each half of the resulting sum is built
in increasing order by merging rotated translates. The final order is checked
independently, so the proof only needs completeness of the generator.
-/

set_option autoImplicit false
namespace Hickerson.Residue

private theorem weights_mem {Q q c z : ℕ} {qs : List ℕ}
    (h : (q,c) ∈ weights Q qs z) : q ∈ qs := by
  induction qs generalizing z with
  | nil => simp [weights] at h
  | cons _ _ ih =>
    simp only [weights, List.mem_cons, Prod.mk.injEq] at h
    exact List.mem_cons.mpr (h.imp And.left (fun h' => ih h'))

private theorem mem_merge {x : ℕ} {xs ys : List ℕ} {k : ℕ} :
    x ∈ merge k xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction k generalizing xs ys with
  | zero => simp [merge]
  | succ _ ih =>
    cases ys with
    | nil => simp [merge]
    | cons y ys =>
      cases xs with
      | nil => simp [merge]
      | cons z xs =>
        rw [merge]
        cases Nat.ble z y <;> simp only [Bool.cond_false, Bool.cond_true, List.mem_cons, ih] <;> tauto

private theorem mem_rotate {x Q t : ℕ} {xs : List ℕ} (h : x ∈ xs) :
    (x+t) % Q ∈ rotate Q t xs := by
  let p := fun z => Nat.blt z (Q-t)
  have h' : x ∈ xs.takeWhile p ++ xs.dropWhile p := by
    rwa [List.takeWhile_append_dropWhile]
  apply List.mem_append.mpr
  rcases List.mem_append.mp h' with ht | hd
  · exact Or.inr (List.mem_map.mpr ⟨x,ht,rfl⟩)
  · exact Or.inl (List.mem_map.mpr ⟨x,hd,rfl⟩)

private theorem mem_copies {Q c x i k f : ℕ} {xs : List ℕ}
    (hx : x ∈ xs) (hi : i ≤ k) (hb : x < Q) :
    (x + c*i) % Q ∈ copies Q c f xs k := by
  induction k with
  | zero =>
    rw [show i = 0 by omega, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hb, copies]
    exact hx
  | succ k ih =>
    rw [copies, mem_merge]
    by_cases h : i ≤ k
    · exact Or.inl (ih h)
    · right
      rw [show i = k+1 by omega, ← Nat.add_mod_mod]
      exact mem_rotate hx

private theorem mem_generate {Q n d : ℕ} {cs : List (ℕ × ℕ)} (hQ : 0 < Q)
    (hc : ∀ r ∈ cs, (r.2 * r.1) % Q = 0 ∧ n % r.1 < d) :
    (total cs * n) % Q ∈ generate Q d cs := by
  induction cs with
  | nil => simp [total, generate]
  | cons r cs ih =>
    obtain ⟨hm,hd⟩ := hc r List.mem_cons_self
    have hm' : r.2 * (n % r.1) ≡ r.2 * n [MOD Q] := by
      have hm₀ : r.2 * r.1 ≡ 0 [MOD Q] := by simpa [Nat.ModEq] using hm
      have h := (hm₀.mul_right (n/r.1)).add_left (r.2 * (n % r.1))
      rw [Nat.zero_mul, Nat.add_zero, Nat.mul_assoc, ← Nat.left_distrib,
        Nat.mod_add_div] at h
      exact h.symm
    have heq : total (r::cs) = total cs + r.2 := by simp [total, Nat.add_comm]
    have heq' := (hm'.add_left (total cs * n)).symm
    unfold Nat.ModEq at heq'
    rw [heq, Nat.add_mul, heq', ← Nat.mod_add_mod, generate]
    exact mem_copies (ih fun u hu => hc u (List.mem_cons_of_mem _ hu))
      (by omega) (Nat.mod_lt _ hQ)

private theorem ordered_sound {xs : List ℕ} (ho : ordered xs = true) :
    xs.Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [ordered, Bool.and_eq_true] at ho
      have hxy := Nat.le_of_ble_eq_true ho.1
      have h := ih ho.2
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact Nat.le_trans hxy ((List.pairwise_cons.mp h).1 z hz)

private theorem row_sound {allow : ℕ → Bool} {x y H : ℕ} {ys : List ℕ}
    (ho : ys.Pairwise (· ≤ ·)) (hy : y ∈ ys) (hu : y ≤ x+H)
    (h : row allow x H ys = true) : allow (y-x) = true := by
  induction ys with
  | nil => simp at hy
  | cons z zs ih =>
    have hz := List.pairwise_cons.mp ho
    have hzy : z ≤ y := by
      rcases List.mem_cons.mp hy with rfl | hm
      · exact Nat.le_refl _
      · exact hz.1 _ hm
    have hle : Nat.blt (x+H) z = false := by
      cases e : Nat.blt (x+H) z with
      | false => rfl
      | true =>
        have : x+H < z := Nat.le_of_ble_eq_true e
        omega
    rw [row, hle, Bool.false_or, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hy with rfl | hm
    · exact h.1
    · exact ih hz.2 hm h.2

private theorem scan_sound {allow : ℕ → Bool} {x y L H k : ℕ} {xs ys : List ℕ}
    (ox : xs.Pairwise (· ≤ ·)) (oy : ys.Pairwise (· ≤ ·))
    (hx : x ∈ xs) (hy : y ∈ ys) (hl : x+L ≤ y) (hu : y ≤ x+H)
    (h : scan allow L H k xs ys = true) : allow (y-x) = true := by
  induction k generalizing xs ys with
  | zero => simp [scan] at h
  | succ k ih =>
    cases xs with
    | nil => simp at hx
    | cons a as =>
      cases ys with
      | nil => simp at hy
      | cons b bs =>
        rw [scan] at h
        cases hb : Nat.blt b (a+L) with
        | true =>
          rw [hb, Bool.cond_true] at h
          have hba := Nat.le_of_ble_eq_true hb
          have hax : a ≤ x := by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact Nat.le_refl _
            · exact (List.pairwise_cons.mp ox).1 _ hx
          exact ih ox (List.pairwise_cons.mp oy).2 hx
            ((List.mem_cons.mp hy).resolve_left (by omega)) h
        | false =>
          rw [hb, Bool.cond_false, Bool.and_eq_true] at h
          rcases List.mem_cons.mp hx with rfl | hx
          · exact row_sound oy hy hu (by rw [row]; exact h.1)
          · exact ih (List.pairwise_cons.mp ox).2 oy hx hy h.2

private theorem window_eq (n d : ℕ) : window n d = W n d := by
  unfold W
  induction d with
  | zero => rfl
  | succ k ih => rw [window, Nat.descFactorial_succ, ih]

private theorem factorial_eq (M : ℕ) : factorial M = M.factorial := by
  induction M with
  | zero => rfl
  | succ k ih => rw [factorial, Nat.factorial_succ, ih]

private theorem exclude_sound {d M n : ℕ} {w : List (ℕ × ℕ)}
    (h : exclude d M w n = true)
    (hs : ∀ p : ℕ, p.Prime → p ∣ W n d → p ≤ M) : False := by
  obtain ⟨⟨t,i⟩,_,hw⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, window_eq, factorial_eq] at hw
  obtain ⟨⟨ht,hi⟩,ht'⟩ := hw
  obtain ⟨p,hp,hpt⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
  have hm := hs p hp (hpt.trans (Nat.dvd_of_mod_eq_zero ht))
  have hf := Nat.dvd_factorial hp.pos hm
  have hmod : M.factorial * i ≡ 1 [MOD t] := hi.trans (Nat.mod_eq_of_lt ht').symm
  exact hp.not_dvd_one ((hmod.dvd_iff hpt).mp (dvd_mul_of_dvd_left hf _))

private theorem match_sound {d L H M Q n : ℕ} {w : List (ℕ × ℕ)}
    {a b : List (ℕ × ℕ)} (h : matchHalves d L H M Q w a b = true)
    (lo : L ≤ n) (hi : n ≤ H) (hn : n < Q)
    (hs : ∀ p : ℕ, p.Prime → p ∣ W n d → p ≤ M)
    (hc : ∀ r ∈ a ++ b, (r.2 * r.1) % Q = 0 ∧ n % r.1 < d)
    (ht : total (a ++ b) % Q = 1) : False := by
  have hQ : 0 < Q := by omega
  let x := (total a * n) % Q
  let y := (total b * n) % Q
  have hx : x ∈ generate Q d a := mem_generate hQ
    (fun r hr => hc r (List.mem_append.mpr (Or.inl hr)))
  have hy : y ∈ generate Q d b := mem_generate hQ
    (fun r hr => hc r (List.mem_append.mpr (Or.inr hr)))
  have xlt : x < Q := Nat.mod_lt _ hQ
  have ylt : y < Q := Nat.mod_lt _ hQ
  have e : (x+y) % Q = n := by
    have he : total (a ++ b) = total a + total b := by simp [total]
    unfold x y
    rw [← Nat.add_mod, ← Nat.add_mul, ← he, Nat.mul_mod, ht, Nat.one_mul,
      Nat.mod_mod, Nat.mod_eq_of_lt hn]
  have eq : x+y = n ∨ x+y = Q+n := by
    by_cases hlt : x+y < Q
    · exact Or.inl ((Nat.mod_eq_of_lt hlt).symm.trans e)
    · rw [Nat.mod_eq_sub_mod (by omega : Q ≤ x+y),
        Nat.mod_eq_of_lt (by omega : x+y-Q < Q)] at e
      omega
  have mem : Q-x+n ∈ generate Q d b ++ (generate Q d b).map (· + Q) := by
    apply List.mem_append.mpr
    rcases eq with e₁ | e₂
    · exact Or.inr (List.mem_map.mpr ⟨y,hy,by omega⟩)
    · exact Or.inl (by rwa [show Q-x+n = y by omega])
  simp only [matchHalves, Bool.and_eq_true] at h
  have ha := scan_sound (ordered_sound h.1.1) (ordered_sound h.1.2)
    (List.mem_map.mpr ⟨x,List.mem_reverse.mpr hx,rfl⟩) mem
    (Nat.add_le_add_left lo _) (Nat.add_le_add_left hi _) h.2
  rw [Nat.add_sub_cancel_left] at ha
  exact exclude_sound ha hs

/-- A successful check rules out a supported interval satisfying this job. -/
theorem sound {d L H M n : ℕ} {mods : List (ℕ × ℕ)} {cert : Cert}
    (h : check d L H M mods cert = true) (lo : L ≤ n) (hi : n ≤ H)
    (hs : ∀ p : ℕ, p.Prime → p ∣ W n d → p ≤ M)
    (hr : ∀ pe ∈ mods, n % (pe.1 ^ pe.2) < d) : False := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hQ,ht⟩,hc⟩,hm⟩ := h
  apply match_sound hm lo hi (Nat.lt_of_le_of_lt hi (Nat.le_of_ble_eq_true hQ)) hs
  · rw [List.take_append_drop]
    rintro ⟨q,c⟩ hm'
    obtain ⟨pe,hpe,rfl⟩ := List.mem_map.mp (weights_mem hm')
    exact ⟨hc _ hm', hr pe hpe⟩
  · rwa [List.take_append_drop]

end Hickerson.Residue

namespace Hickerson

/-- The exclusion conclusion for all jobs in a fixed band. -/
def BandReject (d L H M : ℕ) (jobs : List (List (ℕ × ℕ))) : Prop :=
  ∀ mods ∈ jobs, ∀ n : ℕ, L ≤ n → n ≤ H →
    (∀ p : ℕ, p.Prime → p ∣ W n d → p ≤ M) →
    (∀ pe ∈ mods, n % (pe.1 ^ pe.2) < d) → False

/-- Transfer the purely arithmetic check to the interval support statement. -/
theorem Residue.Pass.reject {d L H M : ℕ} {jobs : List (List (ℕ × ℕ))}
    (h : Residue.Pass d L H M jobs) : BandReject d L H M jobs := by
  induction h with
  | nil =>
    intro _ hm
    simp at hm
  | cons c h _ ih =>
    intro m hm n lo hi hp hr
    rcases List.mem_cons.mp hm with rfl | hm
    · exact Residue.sound h lo hi hp hr
    · exact ih m hm n lo hi hp hr

end Hickerson
