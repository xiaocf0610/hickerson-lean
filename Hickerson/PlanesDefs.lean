module

public import Hickerson.Defs

@[expose] public section

namespace Hickerson

/-- Output of the covering argument for a single closed band. -/
def BandCover (d L H M : ℕ) (jobs : List (List (ℕ × ℕ))) : Prop :=
  ∀ {n e : ℕ} {xs : List ℕ}, Composite n d → Represents n d e xs →
    L ≤ n → n ≤ H →
    ∃ mods ∈ jobs, (∀ p : ℕ, p.Prime → p ∣ W n d → p ≤ M) ∧
      ∀ pe ∈ mods, n % (pe.1 ^ pe.2) < d

end Hickerson
