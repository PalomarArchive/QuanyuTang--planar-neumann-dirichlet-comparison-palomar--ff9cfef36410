module

public import PlanarEigenvalueComparison.WeakTests
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Smooth compactly supported test functions are dense in `L²` -/

@[expose] public noncomputable section

open TopologicalSpace
open scoped Distributions InnerProductSpace

namespace PlanarEigenvalueComparison

/-- The linear map from complex test functions to their `L²` classes. -/
def testValueLinear (Ω : Opens Point) : 𝓓(Ω, ℂ) →ₗ[ℂ] L2 Ω where
  toFun φ := H1.value Ω (H1.ofTest φ)
  map_add' φ ψ := by rw [H1.ofTest_add, map_add]
  map_smul' c φ := by rw [H1.ofTest_smul, map_smul, RingHom.id_apply]

theorem denseRange_testValueLinear (Ω : Opens Point) : DenseRange (testValueLinear Ω) := by
  change Dense ((testValueLinear Ω).range : Set (L2 Ω))
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  rw [Submodule.eq_bot_iff]
  intro u hu
  apply eq_of_inner_realTestValue
  intro φ
  rw [inner_zero_right, ← value_of_complexTest φ]
  exact hu (testValueLinear Ω (complexTest φ)) ⟨complexTest φ, rfl⟩

end PlanarEigenvalueComparison
