module

public import PlanarEigenvalueComparison.TangentialForm

/-! # The coordinate boundary pairing on the Dirichlet trace quotient -/

@[expose] public noncomputable section

set_option maxHeartbeats 1050000

open TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

/-- The weak pairing with multiplication by the `i`th component of the
outward normal, expressed without a choice of a boundary parametrization. -/
def boundaryCoordinateForm (Ω : Opens Point) (i : Fin 2) : H1 Ω →ₗ⋆[ℂ] H1 Ω →ₗ[ℂ] ℂ :=
  let d := ((PiLp.proj 2 (fun _ : Fin 2 => L2 Ω) i).comp (H1.gradient Ω)).toLinearMap
  let v := (H1.value Ω).toLinearMap
  ((innerₛₗ ℂ).comp d).compl₂ v + ((innerₛₗ ℂ).comp v).compl₂ d

theorem boundaryCoordinateForm_apply (i : Fin 2) (u v : H1 Ω) : boundaryCoordinateForm Ω i u v =
    ⟪H1.gradient Ω u i, H1.value Ω v⟫_ℂ + ⟪H1.value Ω u, H1.gradient Ω v i⟫_ℂ := rfl

theorem boundaryCoordinateForm_isSymm (i : Fin 2) : (boundaryCoordinateForm Ω i).IsSymm := by
  constructor
  intro u v
  rw [boundaryCoordinateForm_apply, boundaryCoordinateForm_apply, map_add, inner_conj_symm, inner_conj_symm, add_comm]

theorem boundaryCoordinateForm_of_left_mem_H10 (i : Fin 2) {u : H1 Ω} (hu : u ∈ H10 Ω) (v : H1 Ω) :
    boundaryCoordinateForm Ω i u v = 0 := by
  rw [boundaryCoordinateForm_apply, weak_gradient_pairing_H10 hu v i, neg_add_cancel]

theorem boundaryCoordinateForm_of_right_mem_H10 (i : Fin 2) {v : H1 Ω} (hv : v ∈ H10 Ω) (u : H1 Ω) :
    boundaryCoordinateForm Ω i u v = 0 := by
  rw [← (boundaryCoordinateForm_isSymm i).eq v u, boundaryCoordinateForm_of_left_mem_H10 i hv, map_zero]

theorem tangentialForm_conj_swap (u v : H1 Ω) :
    (starRingEnd ℂ) (tangentialForm Ω u v) = -tangentialForm Ω v u := by
  rw [tangentialForm_apply, tangentialForm_apply, map_sub, inner_conj_symm, inner_conj_symm, neg_sub]

theorem tangentialForm_of_right_mem_H10 {v : H1 Ω} (hv : v ∈ H10 Ω) (u : H1 Ω) :
    tangentialForm Ω u v = 0 := by
  have h := tangentialForm_conj_swap v u
  rw [tangentialForm_of_left_mem_H10 hv, map_zero] at h
  exact neg_eq_zero.mp h.symm

theorem boundaryCoordinateForm_congr_left (i : Fin 2) {u v : H1 Ω} (h : u - v ∈ H10 Ω) (w : H1 Ω) :
    boundaryCoordinateForm Ω i u w = boundaryCoordinateForm Ω i v w := by
  have he := boundaryCoordinateForm_of_left_mem_H10 i h w
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at he
  exact he

theorem boundaryCoordinateForm_congr_right (i : Fin 2) {u v : H1 Ω} (h : u - v ∈ H10 Ω) (w : H1 Ω) :
    boundaryCoordinateForm Ω i w u = boundaryCoordinateForm Ω i w v := by
  have he := boundaryCoordinateForm_of_right_mem_H10 i h w
  rwa [map_sub, sub_eq_zero] at he

theorem tangentialForm_congr_left {u v : H1 Ω} (h : u - v ∈ H10 Ω) (w : H1 Ω) :
    tangentialForm Ω u w = tangentialForm Ω v w := by
  have he := tangentialForm_of_left_mem_H10 h w
  rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at he

theorem tangentialForm_congr_right {u v : H1 Ω} (h : u - v ∈ H10 Ω) (w : H1 Ω) :
    tangentialForm Ω w u = tangentialForm Ω w v := by
  have he := tangentialForm_of_right_mem_H10 h w
  rwa [map_sub, sub_eq_zero] at he

end PlanarEigenvalueComparison
