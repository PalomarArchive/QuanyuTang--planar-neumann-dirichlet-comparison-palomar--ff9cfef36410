module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Finite period maps at a simple Dirichlet pole -/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {D W : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [Module.Finite ℂ W]

/-- Multiply the rows along the image of the residue by the distance from
the pole, leaving the rows in the orthogonal complement unchanged. -/
def periodRowScaling (B : D →L[ℂ] W) (ε : ℂ) : W →L[ℂ] W :=
  ε • B.range.starProjection + B.rangeᗮ.starProjection

theorem periodRowScaling_eq_zero_iff (B : D →L[ℂ] W) {ε : ℂ} (hε : ε ≠ 0) (x : W) :
    periodRowScaling B ε x = 0 ↔ x = 0 := by
  let P := B.range.starProjection
  let Q := B.rangeᗮ.starProjection
  constructor
  · intro h
    change ε • P x + Q x = 0 at h
    have hP := congrArg (fun y : W => P y) h
    have hPP : P (P x) = P x := Submodule.starProjection_eq_self_iff.mpr (B.range.starProjection_apply_mem x)
    have hPQ : P (Q x) = 0 :=
      B.range.starProjection_apply_eq_zero_iff.mpr (B.rangeᗮ.starProjection_apply_mem x)
    rw [map_add, map_smul, hPP, hPQ, add_zero, map_zero] at hP
    have h₁ : P x = 0 := (smul_eq_zero.mp hP).resolve_left hε
    have h₂ : Q x = 0 := by simpa only [h₁, smul_zero, zero_add] using h
    have hsum : P x + Q x = x := B.range.starProjection_add_starProjection_orthogonal x
    simpa only [h₁, h₂, add_zero] using hsum.symm
  · rintro rfl
    exact map_zero _

theorem periodRowScaling_cancel_pole (B : D →L[ℂ] W) (F : W →L[ℂ] W) {ε : ℂ} (hε : ε ≠ 0) (x : W) :
    periodRowScaling B ε (ε⁻¹ • B (B.adjoint x) + F x) =
      B (B.adjoint x) + ε • B.range.starProjection (F x) + B.rangeᗮ.starProjection (F x) := by
  let P := B.range.starProjection
  let Q := B.rangeᗮ.starProjection
  let y := B (B.adjoint x)
  have hy : y ∈ B.range := ⟨B.adjoint x, rfl⟩
  have hPy : P y = y := Submodule.starProjection_eq_self_iff.mpr hy
  have hQy : Q y = 0 := B.rangeᗮ.starProjection_apply_eq_zero_iff.mpr (B.range.le_orthogonal_orthogonal hy)
  change ε • P (ε⁻¹ • y + F x) + Q (ε⁻¹ • y + F x) = y + ε • P (F x) + Q (F x)
  rw [map_add, map_add, map_smul, map_smul, hPy, hQy, smul_zero, zero_add, smul_add, smul_smul,
    mul_inv_cancel₀ hε, one_smul]

/-- A positive block on the kernel of the adjoint makes the scaled period
operator invertible at the pole. -/
theorem isUnit_periodAtPole (B : D →L[ℂ] W) (F : W →L[ℂ] W)
    (hF : ∀ x : W, B.adjoint x = 0 → x ≠ 0 → 0 < (⟪x, F x⟫_ℂ).re) :
    IsUnit (B.comp B.adjoint + B.rangeᗮ.starProjection.comp F) := by
  let Q := B.rangeᗮ.starProjection
  let A := B.comp B.adjoint + Q.comp F
  suffices hA : Function.Injective A from ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap) rfl).mp hA⟩
  change Function.Injective A.toLinearMap
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have he : B (B.adjoint x) + Q (F x) = 0 := hx
  have hl : B (B.adjoint x) ∈ B.range := ⟨B.adjoint x, rfl⟩
  have hr : Q (F x) ∈ B.rangeᗮ := B.rangeᗮ.starProjection_apply_mem _
  have ho : ⟪B (B.adjoint x), Q (F x)⟫_ℂ = 0 := hr _ hl
  have hBB : B (B.adjoint x) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have h := congrArg (fun y : W => ⟪B (B.adjoint x), y⟫_ℂ) he
    rwa [inner_add_right, ho, add_zero, inner_zero_right] at h
  have hAdj : B.adjoint x = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [B.adjoint_inner_left, hBB, inner_zero_right]
  have hQ : Q (F x) = 0 := by simpa only [hBB, zero_add] using he
  by_contra hne
  have hn := hF x hAdj hne
  have hxQ : x ∈ B.rangeᗮ := by rw [B.orthogonal_range]; exact hAdj
  have hp : ⟪x, Q (F x)⟫_ℂ = ⟪x, F x⟫_ℂ :=
    B.rangeᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨x, hxQ⟩ (F x)
  rw [← hp, hQ, inner_zero_right] at hn
  simp at hn

end PlanarEigenvalueComparison
