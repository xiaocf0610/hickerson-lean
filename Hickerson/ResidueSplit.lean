module

public import Hickerson.Residue
public import Hickerson.ResidueSplitCore

@[expose] public section

namespace Hickerson

theorem Residue.Split.reject {d L H M : ℕ} {jobs : List (List (ℕ × ℕ))}
    (h : Residue.Split d M jobs L H) : BandReject d L H M jobs := by
  induction h with
  | one p => exact p.reject
  | join z _ _ left right =>
    intro mods hm n lo hi hs hr
    by_cases h : n ≤ z
    · exact left mods hm n lo h hs hr
    · exact right mods hm n (by omega) hi hs hr

end Hickerson
