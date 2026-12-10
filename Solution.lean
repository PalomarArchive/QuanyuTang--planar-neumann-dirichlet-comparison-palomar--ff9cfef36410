module

public import PlanarEigenvalueComparison.OpenSetComparison

@[expose] public section

open PlanarEigenvalueComparison TopologicalSpace

namespace PalomarPlanarComparison

theorem main_result (Ω : Opens Point) (hΩ : IsBoundedLipschitzOpenSet (Ω : Set Point)) (k : ℕ) (hk : 1 ≤ k) :
    neumannEigenvalue Ω (k + 2) < dirichletEigenvalue Ω k :=
  neumannEigenvalue_add_two_lt_dirichletEigenvalue_of_isBoundedLipschitzOpenSet hΩ hk

end PalomarPlanarComparison
