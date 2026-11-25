module

public import PlanarEigenvalueComparison.Main

@[expose] public section

open PlanarEigenvalueComparison TopologicalSpace

namespace PalomarPlanarComparison

theorem main_result (Ω : Opens Point) (hΩ : IsAdmissible (Ω : Set Point)) (k : ℕ) (hk : 1 ≤ k) :
    neumannEigenvalue Ω (k + 2) < dirichletEigenvalue Ω k :=
  neumannEigenvalue_add_two_lt_dirichletEigenvalue hΩ hk

end PalomarPlanarComparison
