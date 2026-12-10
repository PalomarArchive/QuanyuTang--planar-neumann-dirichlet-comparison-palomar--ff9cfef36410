module

public import PlanarEigenvalueComparison.LaplacianSpectrum
public import PlanarEigenvalueComparison.OpenComponents

@[expose] public section

open PlanarEigenvalueComparison TopologicalSpace

namespace PalomarPlanarComparison

/-- The strict two-place shift for the Neumann and Dirichlet spectra on a
nonempty bounded planar Lipschitz open set, indexed from one with multiplicity. -/
theorem main_result (Ω : Opens Point) (hΩ : IsBoundedLipschitzOpenSet (Ω : Set Point)) (k : ℕ) (hk : 1 ≤ k) :
    neumannEigenvalue Ω (k + 2) < dirichletEigenvalue Ω k := by
  sorry

end PalomarPlanarComparison
