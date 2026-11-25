module

public import PlanarEigenvalueComparison.LaplacianSpectrum

@[expose] public section

open PlanarEigenvalueComparison TopologicalSpace

namespace PalomarPlanarComparison

/-- The strict two-place shift for the Neumann and Dirichlet spectra on a
bounded connected planar Lipschitz domain, indexed from one with multiplicity. -/
theorem main_result (Ω : Opens Point) (hΩ : IsAdmissible (Ω : Set Point)) (k : ℕ) (hk : 1 ≤ k) :
    neumannEigenvalue Ω (k + 2) < dirichletEigenvalue Ω k := by
  sorry

end PalomarPlanarComparison
