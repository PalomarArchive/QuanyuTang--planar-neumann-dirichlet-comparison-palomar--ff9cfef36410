/-
The local Lipschitz graph definition is adapted from the Neumann eigenvalue
product formalization of Quanyu Tang and Zuoqin Wang (Apache-2.0).
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Bounded connected Lipschitz domains in the plane -/

@[expose] public noncomputable section

open Set

namespace PlanarEigenvalueComparison

/-- The Euclidean plane with its usual inner product and Lebesgue measure. -/
abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- The coordinates tangential to the chosen graph direction. -/
def tangent (k : Fin 2) (x : Point) : EuclideanSpace ℝ {j : Fin 2 // j ≠ k} :=
  WithLp.toLp 2 (fun j => x j.val)

/-- At each boundary point the set is locally the strict epigraph of a Lipschitz
function after translation and an orthogonal change of coordinates. -/
def HasLipschitzBoundary (Ω : Set Point) : Prop :=
  ∀ p ∈ frontier Ω,
    ∃ (e : Point ≃ₗᵢ[ℝ] Point) (k : Fin 2) (r : ℝ) (K : NNReal)
      (g : EuclideanSpace ℝ {j : Fin 2 // j ≠ k} → ℝ),
      0 < r ∧ g 0 = 0 ∧ LipschitzOnWith K g (Metric.ball 0 r) ∧
        ∀ x ∈ Metric.ball p r, x ∈ Ω ↔ g (tangent k (e (x - p))) < (e (x - p)) k

/-- A bounded, nonempty, connected open set in the plane with Lipschitz boundary.
Nonemptiness is included in `IsConnected`. -/
def IsAdmissible (Ω : Set Point) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ HasLipschitzBoundary Ω

end PlanarEigenvalueComparison
