import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate

/-!
## The external height theorem

We use the same application of the spectral inequality and the local bridge
as in OAI.NumberTheory.Beal.Main. Only its three prerequisites are imported.
-/
namespace Hickerson

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem cyclicHeight : Cyclic.Global Shape.Local :=
  global_of_spectral @Spectral.inequality localBridge

#print axioms cyclicHeight

end Hickerson
