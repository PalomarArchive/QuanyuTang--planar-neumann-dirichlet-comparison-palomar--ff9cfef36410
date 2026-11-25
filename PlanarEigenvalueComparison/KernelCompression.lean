module

public import PlanarEigenvalueComparison.AmbientCompression
public import PlanarEigenvalueComparison.FourierKernelLower
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Comparison of the two Fourier kernel index bounds -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Matrix Set TopologicalSpace
open scoped ComplexOrder Matrix

namespace PlanarEigenvalueComparison

theorem pointMatrixForm_nonnegative_of_posSemidef {X J : Type*} [Fintype J]
    {P : X → X → ℂ} {x : J → X} (h : (Matrix.of fun i j => P (x i) (x j)).PosSemidef) :
    NonnegativeOn (pointMatrixForm P x) ⊤ := by
  intro c _
  have he : pointMatrixForm P x c c = star c ⬝ᵥ ((Matrix.of fun i j => P (x i) (x j)) *ᵥ c) := by
    rw [pointMatrixForm_apply]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact mul_comm _ _
  rw [he]
  exact (Complex.le_def.mp (h.dotProduct_mulVec_nonneg c)).1

theorem pointMatrixForm_add {X J : Type*} [Fintype J] (P Q : X → X → ℂ) (x : J → X) :
    pointMatrixForm (fun a b => P a b + Q a b) x = pointMatrixForm P x + pointMatrixForm Q x := by
  apply LinearMap.ext
  intro c
  apply LinearMap.ext
  intro d
  simp only [LinearMap.add_apply, pointMatrixForm_apply, mul_add, Finset.sum_add_distrib]

variable {Ω M : Opens Point} {s : ℝ}

set_option maxHeartbeats 1700000 in
/-- The gluing identity gives the ambient compressed bound for each finite point matrix. -/
theorem negativeIndexAtMost_fourierResolventPointMatrix_of_gluing
    (hΩM : Ω ≤ M) (hcΩ : IsCompactOperator (formInclusion (H10 Ω)))
    (hM : IsAdmissible M) (hs : 0 < s) (hreg : dirichletEigenspace M s = ⊥)
    {X J : Type*} [Fintype J] (K : X → Point) (a : J → X) (hK : ∀ x, K x ∈ frequencyDisk s)
    (Z : X → H10 M) (R : X → X → ℂ)
    (horth : ∀ x, Z x ∈ (extendH10 hΩM).range.orthogonalBilin (pullbackForm (helmholtzForm M s) (H10 M).subtype))
    (hR : (Matrix.of fun i j => R (a i) (a j)).PosSemidef)
    (hidentity : ∀ x y, fourierResolventKernel hM.2.2.1 s (K x) (K y) =
      helmholtzForm M s (Z x : H1 M) (Z y : H1 M) + geometricKernel s (K x) (K y) * R x y) :
    NegativeIndexAtMost (pointMatrixForm (fourierResolventKernel hM.2.2.1 s) (K ∘ a)) ⊤
      (dirichletCountLT M s - dirichletCountLE Ω s) := by
  let q := pullbackForm (helmholtzForm M s) (H10 M).subtype
  let W := (extendH10 hΩM).range.orthogonalBilin q
  let T := Fintype.linearCombination ℂ (Z ∘ a)
  let R' (x y : X) := geometricKernel s (K x) (K y) * R x y
  have hcM := H10.isCompactOperator_value M hM.2.2.1 hM.2.2.2
  have hW : T.range ≤ W := by
    rw [Fintype.range_linearCombination]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact horth (a i)
  have hPSD : (Matrix.of fun i j => R' (a i) (a j)).PosSemidef :=
    geometricKernel_mul_posSemidef hs (K ∘ a) (fun i => hK (a i)) hR
  have hN := negativeIndexAtMost_pullback_add
    (negativeIndexAtMost_orthogonal_extendH10 hΩM hcΩ hcM hreg) T hW
    (pointMatrixForm_nonnegative_of_posSemidef hPSD)
  have heq : (fun x y => fourierResolventKernel hM.2.2.1 s (K x) (K y)) =
      (fun x y => q (Z x) (Z y) + R' x y) := funext fun x => funext (hidentity x)
  change NegativeIndexAtMost (pointMatrixForm (fun x y => fourierResolventKernel hM.2.2.1 s (K x) (K y)) a) ⊤ _
  rw [heq, pointMatrixForm_add, pointMatrixForm_eq_pullback]
  exact hN

set_option maxHeartbeats 2150000 in
/-- At a Dirichlet threshold the compressed identity cannot hold on a dense
set of frequencies with a nonnegative remaining kernel. -/
theorem false_of_dense_fourier_gluing (hΩM : Ω ≤ M) (hΩ : IsAdmissible Ω) (hM : IsAdmissible M)
    (hs : 0 < s) (hreg : dirichletEigenspace M s = ⊥) {u : H1 Ω}
    (hd : u ∈ dirichletEigenspace Ω s) (hu : u ≠ 0)
    {U : Set (lowFrequencies s : Set Point)} (hU : Dense U)
    (Z : U → H10 M) (R : U → U → ℂ)
    (horth : ∀ x, Z x ∈ (extendH10 hΩM).range.orthogonalBilin (pullbackForm (helmholtzForm M s) (H10 M).subtype))
    (hR : ∀ {J : Type} [Fintype J] (a : J → U), (Matrix.of fun i j => R (a i) (a j)).PosSemidef)
    (hidentity : ∀ x y : U, fourierResolventKernel hM.2.2.1 s (angularFrequency x.val) (angularFrequency y.val) =
      helmholtzForm M s (Z x : H1 M) (Z y : H1 M) +
        geometricKernel s (angularFrequency x.val) (angularFrequency y.val) * R x y) : False := by
  let K (x : U) := angularFrequency x.val
  have hcΩ := H10.isCompactOperator_value Ω hΩ.2.2.1 hΩ.2.2.2
  have hcM := H10.isCompactOperator_value M hM.2.2.1 hM.2.2.2
  have hn := dirichletCountLT_pos_of_dirichletResonance hΩM hcM hreg hd hu
  let L := eigenvalueSubspaceLE (H10 Ω) s
  let _ : Module.Finite ℂ L := finite_eigenvalueSubspaceLE hcΩ s
  have huL : u ∈ L := le_iSup (fun t : Iic s => eigenspace (H10 Ω) t) ⟨s, le_rfl⟩ hd
  have hdpos : 0 < dirichletCountLE Ω s := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨u, huL⟩, fun he => hu (congrArg Subtype.val he)⟩
  obtain ⟨J, V, hV, hVneg, hVdim⟩ := exists_negative_fourierResolventPointMatrix hM.2.2.1 hM.2.2.2 hs hreg hU
  let a : J → U := fun j => j.val
  have hK (x : U) : K x ∈ frequencyDisk s := x.val.property
  have hub := negativeIndexAtMost_fourierResolventPointMatrix_of_gluing hΩM hcΩ hM hs hreg K a hK Z R horth
    (hR a) hidentity V le_top hV hVneg
  change Module.finrank ℂ V = dirichletCountLT M s at hVdim
  omega

end PlanarEigenvalueComparison
