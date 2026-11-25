module

public import PlanarEigenvalueComparison.BoundaryPairing
public import PlanarEigenvalueComparison.PlaneWaves
import Mathlib.Tactic.Ring

/-! # Weak tangential identities of componentwise plane-wave traces -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5
set_option maxHeartbeats 1300000

open TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

/-- The boundary tangential identity of a plane wave with frequency `K`.
The identity is unchanged when the argument is modified by an `H¹₀` function. -/
def HasPlaneWaveTangentialTrace (u : H1 Ω) (K : Point) : Prop :=
  ∀ v : H1 Ω, tangentialForm Ω u v =
    -(Complex.I * (K 0 : ℂ)) * boundaryCoordinateForm Ω 1 u v +
      (Complex.I * (K 1 : ℂ)) * boundaryCoordinateForm Ω 0 u v

theorem HasPlaneWaveTangentialTrace.congr {u v : H1 Ω} {K : Point}
    (h : u - v ∈ H10 Ω) (hv : HasPlaneWaveTangentialTrace v K) : HasPlaneWaveTangentialTrace u K := by
  intro w
  rw [tangentialForm_congr_left h, boundaryCoordinateForm_congr_left _ h,
    boundaryCoordinateForm_congr_left _ h, hv w]

theorem HasPlaneWaveTangentialTrace.right {v : H1 Ω} {K : Point}
    (hv : HasPlaneWaveTangentialTrace v K) (u : H1 Ω) : tangentialForm Ω u v =
    -(Complex.I * (K 0 : ℂ)) * boundaryCoordinateForm Ω 1 u v +
      (Complex.I * (K 1 : ℂ)) * boundaryCoordinateForm Ω 0 u v := by
  rw [← neg_inj, ← tangentialForm_conj_swap v u, hv u]
  simp only [map_add, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
    (boundaryCoordinateForm_isSymm (Ω := Ω) _).eq]
  ring

set_option maxHeartbeats 1350000 in
/-- The tangential identity follows if the coordinate derivatives agree
with the plane-wave rule modulo compactly supported corrections. -/
theorem hasPlaneWaveTangentialTrace_of_derivativeCorrections (u : H1 Ω) (K : Point)
    (a b : H1 Ω) (ha : a ∈ H10 Ω) (hb : b ∈ H10 Ω)
    (hx : H1.gradient Ω u 0 = (Complex.I * (K 0 : ℂ)) • H1.value Ω u + H1.value Ω a)
    (hy : H1.gradient Ω u 1 = (Complex.I * (K 1 : ℂ)) • H1.value Ω u + H1.value Ω b)
    (hcomm : H1.gradient Ω a 1 - H1.gradient Ω b 0 =
      (Complex.I * (K 1 : ℂ)) • H1.gradient Ω u 0 -
        (Complex.I * (K 0 : ℂ)) • H1.gradient Ω u 1) : HasPlaneWaveTangentialTrace u K := by
  intro v
  let c : Fin 2 → ℂ := fun i => Complex.I * (K i : ℂ)
  have hc (i : Fin 2) : (starRingEnd ℂ) (c i) = -c i := by
    simp only [c, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hi : ⟪H1.value Ω a, H1.gradient Ω v 1⟫_ℂ - ⟪H1.value Ω b, H1.gradient Ω v 0⟫_ℂ =
      -(c 0 * ⟪H1.gradient Ω u 1, H1.value Ω v⟫_ℂ) + c 1 * ⟪H1.gradient Ω u 0, H1.value Ω v⟫_ℂ := by
    calc
      _ = -⟪H1.gradient Ω a 1 - H1.gradient Ω b 0, H1.value Ω v⟫_ℂ := by
        rw [inner_sub_left, weak_gradient_pairing_H10 ha v 1, weak_gradient_pairing_H10 hb v 0]
        ring
      _ = _ := by rw [hcomm, inner_sub_left, inner_smul_left, inner_smul_left, hc, hc]; ring
  change tangentialForm Ω u v = -c 0 * boundaryCoordinateForm Ω 1 u v + c 1 * boundaryCoordinateForm Ω 0 u v
  rw [tangentialForm_apply, boundaryCoordinateForm_apply, boundaryCoordinateForm_apply]
  nth_rw 1 [show H1.gradient Ω u 0 = c 0 • H1.value Ω u + H1.value Ω a from hx]
  nth_rw 1 [show H1.gradient Ω u 1 = c 1 • H1.value Ω u + H1.value Ω b from hy]
  simp only [inner_add_left, inner_smul_left, hc]
  linear_combination hi

set_option maxHeartbeats 720000 in
theorem planeWaveH1_hasPlaneWaveTangentialTrace (hb : Bornology.IsBounded (Ω : Set Point)) (K : Point) :
    HasPlaneWaveTangentialTrace (planeWaveH1 hb K) K := by
  refine hasPlaneWaveTangentialTrace_of_derivativeCorrections _ _ 0 0
    (Submodule.zero_mem _) (Submodule.zero_mem _) ?_ ?_ ?_
  · simp [gradient_planeWaveH1]
  · simp [gradient_planeWaveH1]
  · simp only [map_zero, PiLp.zero_apply, sub_self, gradient_planeWaveH1, smul_smul]
    rw [mul_comm (Complex.I * (K 1 : ℂ)) (Complex.I * (K 0 : ℂ)), sub_self]

end PlanarEigenvalueComparison
