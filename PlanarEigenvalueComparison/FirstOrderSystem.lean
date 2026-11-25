module

public import PlanarEigenvalueComparison.BoundaryPairing
public import PlanarEigenvalueComparison.Laplacian
import Mathlib.Tactic.LinearCombination

/-! # The first-order conjugation equations and their weak Green identities -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5
set_option maxHeartbeats 2500000

open TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

/-- The first-order equations at energy `κ²` for a solution and a conjugate. -/
structure FirstOrderPair (κ : ℝ) (h g : H1 Ω) : Prop where
  dx : H1.gradient Ω g 0 = (Complex.I * (κ : ℂ)) • H1.value Ω g + Complex.I • H1.gradient Ω h 1
  dy : H1.gradient Ω g 1 = (-Complex.I) • H1.gradient Ω h 0 + (κ : ℂ) • H1.value Ω h

theorem FirstOrderPair.add {κ : ℝ} {h g h' g' : H1 Ω} (hp : FirstOrderPair κ h g) (hp' : FirstOrderPair κ h' g') :
    FirstOrderPair κ (h + h') (g + g') := by
  constructor
  · simp only [map_add, PiLp.add_apply, hp.dx, hp'.dx, smul_add]
    abel
  · simp only [map_add, PiLp.add_apply, hp.dy, hp'.dy, smul_add]
    abel

theorem FirstOrderPair.smul {κ : ℝ} {h g : H1 Ω} (hp : FirstOrderPair κ h g) (a : ℂ) :
    FirstOrderPair κ (a • h) (a • g) := by
  constructor
  · simp only [map_smul, PiLp.smul_apply, hp.dx, smul_add, smul_smul]
    rw [mul_comm a (Complex.I * (κ : ℂ)), mul_comm a Complex.I]
  · simp only [map_smul, PiLp.smul_apply, hp.dy, smul_add, smul_smul]
    rw [mul_comm a (-Complex.I), mul_comm a (κ : ℂ)]

theorem FirstOrderPair.dx_left {κ : ℝ} {h g : H1 Ω} (hp : FirstOrderPair κ h g) :
    H1.gradient Ω h 0 = Complex.I • H1.gradient Ω g 1 - (Complex.I * (κ : ℂ)) • H1.value Ω h := by
  let v := H1.value Ω h
  let d := H1.gradient Ω h 0
  change d = Complex.I • H1.gradient Ω g 1 - (Complex.I * (κ : ℂ)) • v
  rw [show H1.gradient Ω g 1 = (-Complex.I) • d + (κ : ℂ) • v from hp.dy]
  have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  simp only [smul_add, smul_smul, hI, one_smul, add_sub_cancel_right]

theorem FirstOrderPair.dy_left {κ : ℝ} {h g : H1 Ω} (hp : FirstOrderPair κ h g) :
    H1.gradient Ω h 1 = (-Complex.I) • H1.gradient Ω g 0 - (κ : ℂ) • H1.value Ω g := by
  let v := H1.value Ω g
  let d := H1.gradient Ω h 1
  have hI : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  have hc : (-Complex.I) * (Complex.I * (κ : ℂ)) = (κ : ℂ) := by rw [← mul_assoc, hI, one_mul]
  change d = (-Complex.I) • H1.gradient Ω g 0 - (κ : ℂ) • v
  rw [show H1.gradient Ω g 0 = (Complex.I * (κ : ℂ)) • v + Complex.I • d from hp.dx]
  simp only [smul_add, smul_smul, hc, hI, one_smul, add_sub_cancel_left]

theorem FirstOrderPair.green_right {κ : ℝ} {h g : H1 Ω} (hp : FirstOrderPair κ h g) (u : H1 Ω) :
    helmholtzForm Ω (κ ^ 2) u g = (Complex.I * (κ : ℂ)) * boundaryCoordinateForm Ω 0 u g +
      Complex.I * tangentialForm Ω u h + (κ : ℂ) * boundaryCoordinateForm Ω 1 u h := by
  change energy Ω u g - (((κ ^ 2 : ℝ) : ℂ)) * mass Ω u g = _
  simp only [energy_apply, PiLp.inner_apply, Fin.sum_univ_two, mass_apply, boundaryCoordinateForm_apply,
    tangentialForm_apply, hp.dx, hp.dy, inner_add_right, inner_smul_right, Complex.ofReal_pow]
  linear_combination -((κ : ℂ) ^ 2 * ⟪H1.value Ω u, H1.value Ω g⟫_ℂ +
    (κ : ℂ) * ⟪H1.value Ω u, H1.gradient Ω h 1⟫_ℂ) * Complex.I_mul_I

theorem FirstOrderPair.green_left {κ : ℝ} {h g : H1 Ω} (hp : FirstOrderPair κ h g) (u : H1 Ω) :
    helmholtzForm Ω (κ ^ 2) u h = Complex.I * tangentialForm Ω u g -
      (κ : ℂ) * boundaryCoordinateForm Ω 1 u g - (Complex.I * (κ : ℂ)) * boundaryCoordinateForm Ω 0 u h := by
  change energy Ω u h - (((κ ^ 2 : ℝ) : ℂ)) * mass Ω u h = _
  simp only [energy_apply, PiLp.inner_apply, Fin.sum_univ_two, mass_apply, boundaryCoordinateForm_apply,
    tangentialForm_apply, hp.dx_left, hp.dy_left, inner_sub_right, inner_smul_right, Complex.ofReal_pow]
  linear_combination ((κ : ℂ) * ⟪H1.value Ω u, H1.gradient Ω g 1⟫_ℂ -
    (κ : ℂ) ^ 2 * ⟪H1.value Ω u, H1.value Ω h⟫_ℂ) * Complex.I_mul_I

/-- Both entries of a first-order pair solve the weak Helmholtz equation. -/
theorem FirstOrderPair.mem_helmholtzSolutions {κ : ℝ} {h g : H1 Ω} (hp : FirstOrderPair κ h g) :
    h ∈ helmholtzSolutions Ω (κ ^ 2) ∧ g ∈ helmholtzSolutions Ω (κ ^ 2) := by
  constructor <;> intro u hu
  · rw [hp.green_left, tangentialForm_of_left_mem_H10 hu, boundaryCoordinateForm_of_left_mem_H10 _ hu,
      boundaryCoordinateForm_of_left_mem_H10 _ hu]
    simp
  · rw [hp.green_right, tangentialForm_of_left_mem_H10 hu, boundaryCoordinateForm_of_left_mem_H10 _ hu,
      boundaryCoordinateForm_of_left_mem_H10 _ hu]
    simp

end PlanarEigenvalueComparison
