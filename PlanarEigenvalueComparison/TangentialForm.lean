module

public import PlanarEigenvalueComparison.RotatedGradient
public import PlanarEigenvalueComparison.WeakTests
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Tangential boundary pairing as a bulk integral -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

/-- The bulk pairing of a gradient with a rotated gradient. -/
def tangentialForm (Ω : Opens Point) : H1 Ω →ₗ⋆[ℂ] H1 Ω →ₗ[ℂ] ℂ :=
  ((innerₛₗ ℂ).comp (H1.gradient Ω).toLinearMap).compl₂ (rotatedGradient Ω).toLinearMap

set_option maxHeartbeats 750000 in
theorem tangentialForm_apply (a b : H1 Ω) : tangentialForm Ω a b =
    ⟪H1.gradient Ω a 0, H1.gradient Ω b 1⟫_ℂ - ⟪H1.gradient Ω a 1, H1.gradient Ω b 0⟫_ℂ := by
  change ⟪H1.gradient Ω a, rotateField Ω (H1.gradient Ω b)⟫_ℂ = _
  rw [PiLp.inner_apply, Fin.sum_univ_two, rotateField_apply_zero, rotateField_apply_one, inner_neg_right]
  rfl

set_option maxHeartbeats 750000 in
theorem fderiv_secondPartial_comm {f : Point → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x v w : Point) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = fderiv ℝ (fun y => fderiv ℝ f y v) x w := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)) x
  have hsymm := hf.contDiffAt.isSymmSndFDerivAt (x := x) (by simp [minSmoothness])
  rw [fderiv_clm_apply hdf (differentiableAt_const w), fderiv_clm_apply hdf (differentiableAt_const v)]
  simpa [IsSymmSndFDerivAt] using hsymm v w

private theorem testPartial_comm (φ : 𝓓(Ω, ℂ)) (i j : Fin 2) :
    testPartial i (testPartial j φ) = testPartial j (testPartial i φ) := by
  ext x
  have he (k : Fin 2) : (testPartial k φ : Point → ℂ) =
      fun y => fderiv ℝ φ y (EuclideanSpace.single k 1) := funext (testPartial_apply k φ)
  rw [testPartial_apply i, testPartial_apply j, he j, he i]
  exact fderiv_secondPartial_comm φ.contDiff x _ _

private theorem gradient_ofTest_eq_value_testPartial (φ : 𝓓(Ω, ℂ)) (i : Fin 2) :
    H1.gradient Ω (H1.ofTest φ) i = H1.value Ω (H1.ofTest (testPartial i φ)) := by
  rw [H1.value_ofTest]
  apply Lp.ext
  filter_upwards [(testPartial_memLp φ i).coeFn_toLp, (test_memLp (testPartial i φ)).coeFn_toLp] with x hx hy
  change (testPartial_memLp φ i).toLp _ x = (test_memLp (testPartial i φ)).toLp _ x
  rw [hx, hy, testPartial_apply]

private theorem tangentialForm_test_left (φ : 𝓓(Ω, ℂ)) (u : H1 Ω) :
    tangentialForm Ω (H1.ofTest φ) u = 0 := by
  rw [tangentialForm_apply, gradient_ofTest_eq_value_testPartial φ 0, gradient_ofTest_eq_value_testPartial φ 1]
  have h₀ := weak_gradient_pairing_test (testPartial 0 φ) u 1
  have h₁ := weak_gradient_pairing_test (testPartial 1 φ) u 0
  rw [gradient_ofTest_eq_value_testPartial] at h₀ h₁
  rw [testPartial_comm φ 1 0, h₁, neg_inj] at h₀
  exact sub_eq_zero.mpr h₀.symm

set_option maxHeartbeats 1250000 in
/-- The tangential pairing vanishes when its test argument has zero
Dirichlet trace. In particular a rotated gradient is divergence-free. -/
theorem tangentialForm_of_left_mem_H10 {v : H1 Ω} (hv : v ∈ H10 Ω) (u : H1 Ω) : tangentialForm Ω v u = 0 := by
  let S : Set (H1 Ω) := {a | tangentialForm Ω a u = 0}
  have hS : IsClosed S := isClosed_eq ((H1.gradient Ω).continuous.inner
    (continuous_const (y := rotatedGradient Ω u))) continuous_const
  have hsub : (Submodule.span ℂ (range (H1.ofTest (Ω := Ω))) : Set (H1 Ω)) ⊆ S := by
    intro a ha
    refine Submodule.span_induction (p := fun a _ => a ∈ S) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨φ, rfl⟩
      exact tangentialForm_test_left φ u
    · change tangentialForm Ω 0 u = 0
      simp
    · intro x y _ _ hx hy
      change tangentialForm Ω x u = 0 at hx
      change tangentialForm Ω y u = 0 at hy
      change tangentialForm Ω (x + y) u = 0
      simp [map_add, LinearMap.add_apply, hx, hy]
    · intro c x _ hx
      change tangentialForm Ω x u = 0 at hx
      change tangentialForm Ω (c • x) u = 0
      simp [hx]
  exact closure_minimal hsub hS hv

end PlanarEigenvalueComparison
