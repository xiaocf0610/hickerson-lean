module

public import Hickerson.ResidueCore

@[expose] public section

namespace Hickerson.Residue

/-- In unusually dense bands, use shorter subintervals to bound the length
of each certificate's list of divisor witnesses. -/
inductive Split (d M : Nat) (jobs : List (List (Nat × Nat))) : Nat → Nat → Prop where
  | one {L H : Nat} (h : Pass d L H M jobs) : Split d M jobs L H
  | join {L H : Nat} (z : Nat) (left : Split d M jobs L z)
      (right : Split d M jobs (z+1) H) : Split d M jobs L H

end Hickerson.Residue
