module

public import PlanarEigenvalueComparison.ExteriorGluing
public import PlanarEigenvalueComparison.KernelCompression
public import PlanarEigenvalueComparison.SmoothWaveTraces
public import PlanarEigenvalueComparison.BoundaryWaveEnergy
import PlanarEigenvalueComparison.BoundaryAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Contradiction from a dense family of conjugate Helmholtz solutions -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Matrix Set TopologicalSpace
open scoped ComplexOrder InnerProductSpace Matrix

namespace PlanarEigenvalueComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem posSemidef_formFamily {J : Type*} [Fintype J] {q : SesqForm E} (hq : q.IsSymm)
    {S : Submodule ℂ E} (hS : NonnegativeOn q S) (v : J → E) (hv : ∀ j, v j ∈ S) :
    (Matrix.of fun i j => q (v i) (v j)).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    exact hq.eq (v j) (v i)
  · intro a
    let T := Fintype.linearCombination ℂ v
    have hTa : T a ∈ S := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv i)
    have hreal := hS (T a) hTa
    have him := congrArg Complex.im (hq.eq (T a) (T a))
    change (-(q (T a) (T a)).im) = (q (T a) (T a)).im at him
    have hle : 0 ≤ q (T a) (T a) := Complex.le_def.mpr ⟨by simpa using hreal, by simp; linarith⟩
    have hmat : star a ⬝ᵥ ((Matrix.of fun i j => q (v i) (v j)) *ᵥ a) = pointMatrixForm (fun i j =>
        q (v i) (v j)) id a a := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, Finset.mul_sum, pointMatrixForm_apply,
        id_eq]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change (starRingEnd ℂ) (a i) * (q (v i) (v j) * a j) =
        (starRingEnd ℂ) (a i) * (a j * q (v i) (v j))
      rw [mul_comm (q (v i) (v j)) (a j)]
    have hp : pointMatrixForm (fun i j => q (v i) (v j)) (id : J → J) = pullbackForm q T := by
      simpa only [Function.comp_id] using (pointMatrixForm_eq_pullback q v (id : J → J))
    rw [hmat, hp, pullbackForm_apply]
    exact hle

variable {Ω M : Opens Point} [Fintype (exteriorComponents (Ω : Set Point))]

set_option maxHeartbeats 2950000 in
/-- The glued family and its conjugates give incompatible kernel index bounds. -/
theorem false_of_dense_boundaryWaves (hΩM : Ω ≤ M) (hΩ : IsAdmissible Ω) (hM : IsAdmissible M)
    (χ : ComponentCutoffs (Ω : Set Point)) (outer : exteriorComponents (Ω : Set Point))
    (hinside : exterior (outer : Set Point) ⊆ (M : Set Point))
    (hCb : ∀ C : exteriorComponents (Ω : Set Point), C ≠ outer → Bornology.IsBounded (C : Set Point))
    {κ : ℝ} (hκ : 0 < κ) (hreg : dirichletEigenspace M (κ ^ 2) = ⊥)
    {u : H1 Ω} (hd : u ∈ dirichletEigenspace Ω (κ ^ 2)) (hu : u ≠ 0)
    {U : Set (lowFrequencies (κ ^ 2) : Set Point)} (hU : Dense U)
    (w : ∀ x : U, BoundaryWave hΩ χ outer (κ ^ 2) (angularFrequency x.val.val))
    (hw : ∀ x, (w x).coefficient outer = 1)
    (g : U → H1 Ω) (hg : ∀ x, FirstOrderPair κ (w x).field (g x))
    (S : Submodule ℂ (H1 Ω)) (hS : NonnegativeOn (helmholtzForm Ω (κ ^ 2)) S)
    (hG : ∀ x : U, combinedConjugate κ (angularFrequency x.val.val) (w x).field (g x) ∈ S) : False := by
  let s := κ ^ 2
  let hb := hM.2.2.1
  let K (x : U) := angularFrequency x.val.val
  let d (x : U) : ℂ := ((‖K x‖ ^ 2 - s : ℝ) : ℂ)
  let E (x : U) := exteriorComponentWave χ outer hb (w x).coefficient (K x)
  let B (x : U) := (d x)⁻¹ • combinedConjugate κ (K x) (w x).field (g x)
  let Z (x : U) := (w x).correction hΩM hb hinside (hw x)
  let J (x y : U) := mass (exteriorWithin Ω M) (E x) (E y)
  let R (x y : U) := helmholtzForm Ω s (B x) (B y) + J x y
  have hs : 0 < s := pow_pos hκ 2
  have hK (x : U) : K x ∈ frequencyDisk s := x.val.property
  have hdK (x : U) : ‖K x‖ ^ 2 ≠ s := ne_of_lt (hK x)
  have hdc (x : U) : d x ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hdK x))
  have hc := H10.isCompactOperator_value M hb hM.2.2.2
  apply false_of_dense_fourier_gluing hΩM hΩ hM hs hreg hd hu hU Z R
  · intro x
    exact (w x).correction_orthogonal hΩM hb hinside hc hreg (hw x)
  · intro ι _ a
    have h₁ := posSemidef_formFamily (helmholtzForm_isSymm Ω s) hS (B ∘ a)
      (fun i => Submodule.smul_mem S _ (hG (a i)))
    have hm : (mass (exteriorWithin Ω M)).IsSymm := by
      constructor
      intro x y
      simp only [mass_apply]
      exact inner_conj_symm _ _
    have hn : NonnegativeOn (mass (exteriorWithin Ω M)) ⊤ := by
      intro x _
      rw [mass_apply, ← RCLike.re_eq_complex_re]
      exact inner_self_nonneg
    have h₂ := posSemidef_formFamily hm hn (E ∘ a) (fun _ => Submodule.mem_top)
    exact h₁.add h₂
  · intro x y
    let W := componentWaveOverlap χ outer hb (w x).coefficient (w y).coefficient (K x) (K y)
    let z := ⟪K x, K y⟫_ℝ
    let P := ⟪H1.value M (planeWaveH1 hb (K x)),
      dirichletResolventOnValues M s (H1.value M (planeWaveH1 hb (K y)))⟫_ℂ
    have ht (a : U) : HasPlaneWaveTangentialTrace (w a).field (K a) :=
      HasPlaneWaveTangentialTrace.congr (w a).trace
        (componentWaveLiftH1_tangentialTrace hΩ χ outer (w a).coefficient (K a))
    have hD (i : Fin 2) : boundaryCoordinateForm Ω i (w x).field (w y).field =
        Complex.I * ((K y i : ℂ) - (K x i : ℂ)) * W :=
      boundaryCoordinateForm_componentWaveLift χ outer hb hΩ hΩM hinside hCb (w x).coefficient
        (w y).coefficient (K x) (K y) i (w x).trace (w y).trace
    have hGe := polarized_conjugate_energy (K x) (K y) W (hg x) (hg y) (ht x) (ht y) (hD 0) (hD 1)
    have hZe := (w x).glued_energy hΩM hb hinside hCb hc hreg (w y) (hw x) (hw y) (hdK x) (hdK y)
    have hgap : ((s - z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr
      (ne_of_gt ((le_abs_self _).trans_lt (abs_inner_lt_of_mem_frequencyDisk (hK x) (hK y)))))
    have hm : W + J x y = mass M (planeWaveH1 hb (K x)) (planeWaveH1 hb (K y)) := by
      simp [W, J, E, componentWaveOverlap, hw]
    have hQ : helmholtzForm Ω s (B x) (B y) = helmholtzForm Ω s
        (combinedConjugate κ (K x) (w x).field (g x)) (combinedConjugate κ (K y) (w y).field (g y)) /
          (d x * d y) := by
      simp only [B, d, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul, map_inv₀,
        Complex.conj_ofReal, div_eq_mul_inv, _root_.mul_inv_rev]
      ring
    have he := glued_kernel_algebra (z : ℂ) (s : ℂ) (d x) (d y) (helmholtzForm Ω s (w x).field (w y).field)
      W (J x y) P _ (helmholtzForm M s (Z x : H1 M) (Z y : H1 M))
      (by simpa only [Complex.ofReal_sub] using hgap) (hdc x) (hdc y)
      (by simpa only [s, z, d, K, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow] using hGe)
      (by simpa only [s, z, d, K, Z, W, P, Complex.ofReal_sub] using hZe)
    rw [hm, ← hQ] at he
    change fourierResolventKernel hb s (K x) (K y) = _
    simp only [fourierResolventKernel, geometricKernel, Complex.ofReal_inv, Complex.ofReal_sub, ← mass_apply,
      R, div_eq_mul_inv] at he ⊢
    linear_combination he

end PlanarEigenvalueComparison
