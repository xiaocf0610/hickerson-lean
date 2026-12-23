module

public import Hickerson.PlanesMeta
public meta import Lean.Elab.Command

@[expose] public section

namespace Hickerson.Planes

def trial (p : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => Nat.blt 0 (p % (k+2)) && trial p k

private theorem trial_ok (p k : ℕ) (h : trial p k = true) :
    ∀ i, 2 ≤ i → i ≤ k+1 → ¬ i ∣ p := by
  induction k with
  | zero => intro i hi hi'; omega
  | succ k ih =>
    simp only [trial, Bool.and_eq_true, Nat.blt_eq] at h
    intro i hi hi'
    rcases Nat.eq_or_lt_of_le hi' with rfl | hlt
    · exact fun hd => h.1.ne' (Nat.mod_eq_zero_of_dvd hd)
    · exact ih h.2 i hi (by omega)

theorem of_trial (p k : ℕ) (hp : Nat.ble 2 p = true)
    (hk : Nat.blt p ((k+2)*(k+2)) = true) (ht : trial p k = true) : p.Prime := by
  simp only [Nat.ble_eq, Nat.blt_eq] at *
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, fun i hi hu => trial_ok p k ht i hi ?_⟩
  have := Nat.sqrt_lt.mpr hk
  omega

namespace Build
open Lean Elab Command

elab "#planePrimes " "[" ps:num,* "]" : command => liftCoreM do
  for p in ps.getElems do
    let q := p.getNat
    let k := Nat.sqrt q - 1
    emit (nameOfPrime q) (mkApp (mkConst ``Nat.Prime) (lit q))
      (mkAppN (mkConst ``of_trial) #[lit q, lit k, yes, yes, yes])

end Build
end Hickerson.Planes
