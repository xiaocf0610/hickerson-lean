module

public import Hickerson.PlanesDefs
public import Hickerson.Residue

@[expose] public section

/-!
## Composition of independently checked band certificates

Both checkers must refer to exactly the same lists, support threshold and
range. The endpoints, not the external ordering, determine coverage.
-/
namespace Hickerson

def Cleared (d L H : ℕ) : Prop :=
  ∀ {n e : ℕ} {xs : List ℕ}, Composite n d → Represents n d e xs →
    L ≤ n → n ≤ H → False

theorem clear_band {d L H M : ℕ} {jobs : List (List (ℕ × ℕ))}
    (cover : BandCover d L H M jobs) (reject : BandReject d L H M jobs) :
    Cleared d L H := by
  intro n e xs hc hr hlo hhi
  obtain ⟨job, hj, hs, hres⟩ := cover hc hr hlo hhi
  exact reject job hj n hlo hhi hs hres

theorem Cleared.join {d L a b H : ℕ} (hleft : Cleared d L a)
    (hright : Cleared d b H) (link : b ≤ a+1) : Cleared d L H := by
  intro n e xs hc hr hlo hhi
  rcases le_or_gt n a with hn|hn
  · exact hleft hc hr hlo hn
  · exact hright hc hr (link.trans hn) hhi

theorem Cleared.weaken {d L a b H : ℕ} (h : Cleared d L H)
    (lo : L ≤ a) (hi : b ≤ H) : Cleared d a b := by
  intro n e xs hc hr hlo hhi
  exact h hc hr (lo.trans hlo) (hhi.trans hi)

/-- Adjacent binary bands meet with no gap, uniformly in the bit index. -/
theorem Cleared.link {d L H k : ℕ} (hl : Cleared d L (2^k-1))
    (hr : Cleared d (2^k) H) : Cleared d L H :=
  hl.join hr (by omega)

#print axioms clear_band
#print axioms Cleared.join

end Hickerson
