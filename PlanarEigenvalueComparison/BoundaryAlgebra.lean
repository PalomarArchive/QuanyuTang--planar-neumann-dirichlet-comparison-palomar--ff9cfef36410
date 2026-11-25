module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Scalar identities for the polarized boundary calculation -/

public section

namespace PlanarEigenvalueComparison

/-- The two boundary expressions for the pairing eliminate the mixed terms
in the polarized energy. Here `Q` is the pairing of the two Helmholtz solutions,
and `W` is their boundary overlap integrated over the filled domain and holes. -/
theorem polarized_boundary_algebra (κ p t r v : ℂ) (Q W Ux Uy Vx Vy Dx Dy : ℂ)
    (hU : (κ - p) * Uy + t * Ux = -Q - Complex.I * κ * Dx)
    (hV : (κ - r) * Vy + v * Vx = -Q + Complex.I * κ * Dx)
    (hDx : Dx = Complex.I * (r - p) * W) (hDy : Dy = Complex.I * (v - t) * W) :
    (κ - p) * (κ - r) * (Q + κ * (Uy + Vy)) +
      (κ - p) * (Complex.I * v) * (-Complex.I * κ * Vx + (κ + p) * Dy - t * Dx) -
      (Complex.I * t) * (κ - r) * (Complex.I * κ * Ux + (κ + r) * Dy - v * Dx) + t * v * Q =
      (p * r + t * v - κ ^ 2) * Q +
        ((p ^ 2 + t ^ 2 - κ ^ 2) * (r ^ 2 + v ^ 2 - κ ^ 2) -
          (p * r + t * v - κ ^ 2) ^ 2) * W := by
  calc
    _ = ((κ - p) * (κ - r) + t * v) * Q +
          κ * (κ - r) * ((κ - p) * Uy + t * Ux) +
          κ * (κ - p) * ((κ - r) * Vy + v * Vx) +
          Complex.I * ((κ - p) * v * ((κ + p) * Dy - t * Dx) -
            t * (κ - r) * ((κ + r) * Dy - v * Dx)) := by
        linear_combination (-((κ - p) * v * κ * Vx) - t * (κ - r) * κ * Ux) * Complex.I_mul_I
    _ = (p * r + t * v - κ ^ 2) * Q + Complex.I * (r - p) * (κ ^ 2 - t * v) * Dx +
          Complex.I * ((κ ^ 2 - p ^ 2) * v - (κ ^ 2 - r ^ 2) * t) * Dy := by
        rw [hU, hV]
        ring
    _ = _ := by
      rw [hDx, hDy]
      linear_combination (((r - p) ^ 2 * (κ ^ 2 - t * v) +
        ((κ ^ 2 - p ^ 2) * v - (κ ^ 2 - r ^ 2) * t) * (v - t)) * W) * Complex.I_mul_I

/-- The scalar rearrangement of the polarized identity used after gluing. -/
theorem glued_kernel_algebra (z s dK dL Q W J R G Z : ℂ)
    (hgap : s - z ≠ 0) (hK : dK ≠ 0) (hL : dL ≠ 0)
    (hG : G = (z - s) * Q + (dK * dL - (z - s) ^ 2) * W)
    (hZ : dK * dL * Z = Q - (z - s) * W + dK * dL * R) :
    (W + J) / (s - z) + R = Z + (G / (dK * dL)) / (s - z) + J / (s - z) := by
  rw [hG]
  field_simp
  linear_combination -(s - z) * hZ

end PlanarEigenvalueComparison
