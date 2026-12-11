module

public import PlanarEigenvalueComparison.Definitions

/-! # Bounded connected Lipschitz domains in the plane -/

@[expose] public noncomputable section

open Set

namespace PlanarEigenvalueComparison

/-- A bounded, nonempty, connected open set in the plane with Lipschitz boundary.
Nonemptiness is included in `IsConnected`. -/
def IsAdmissible (Ω : Set Point) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ HasLipschitzBoundary Ω

end PlanarEigenvalueComparison
