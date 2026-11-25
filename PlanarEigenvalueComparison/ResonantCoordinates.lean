module

public import PlanarEigenvalueComparison.PeriodSolution
public import PlanarEigenvalueComparison.Fourier
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination

/-! # Bounded coordinates on the resonant sum -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Set TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

set_option maxHeartbeats 2100000 in
theorem firstOrderPair_seed_orthogonal_null_of_H10 (hb : Bornology.IsBounded (Ω : Set Point))
    {κ : ℝ} {u g : H1 Ω} (hu : u ∈ H10 Ω) (hp : FirstOrderPair κ u g) :
    helmholtzForm Ω (κ ^ 2) (planeWaveH1 hb (seedFrequency κ)) g = 0 ∧ helmholtzForm Ω (κ ^ 2) g g = 0 := by
  let q := helmholtzForm Ω (κ ^ 2)
  let b := boundaryCoordinateForm Ω 0
  let e := planeWaveH1 hb (seedFrequency κ)
  let c := Complex.I * (κ : ℂ)
  have hr (v : H1 Ω) : q v g = c * b v g := by
    rw [hp.green_right, tangentialForm_of_right_mem_H10 hu, boundaryCoordinateForm_of_right_mem_H10 1 hu, mul_zero,
      mul_zero, add_zero, add_zero]
  have he := helmholtzForm_at_seed_left hb κ g
  have he' : q e g = -c * b e g := he
  constructor
  · linear_combination (hr e + he') / 2
  · have h := congrArg (starRingEnd ℂ) (hr g)
    change (starRingEnd ℂ) (q g g) = (starRingEnd ℂ) (c * b g g) at h
    rw [(helmholtzForm_isSymm Ω (κ ^ 2)).eq, map_mul, (boundaryCoordinateForm_isSymm 0).eq,
      show (starRingEnd ℂ) c = -c by simp [c, neg_mul]] at h
    linear_combination (hr g + h) / 2

private theorem injective_sum_of_trace {W T : Type*}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup T] [Module ℂ T]
    (D N : Submodule ℂ W) (A : W →ₗ[ℂ] T) (e : W) (hint : Disjoint D N)
    (hD : ∀ d : D, A d.val = 0) (he : A e ∉ N.map A) :
    Function.Injective ((LinearMap.toSpanSingleton ℂ W e).coprod (D.subtype.coprod N.subtype)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨a, d, n⟩ hx
  have h : a • e + (d.val + n.val) = 0 := hx
  have htrace := congrArg A h
  rw [map_add, map_add, map_smul, hD d, zero_add, map_zero] at htrace
  have ha : a = 0 := by
    by_contra ha
    have ht : a • A e ∈ N.map A := by
      rw [eq_neg_of_add_eq_zero_left htrace]
      exact Submodule.neg_mem _ (Submodule.mem_map_of_mem n.property)
    have hT := Submodule.smul_mem (N.map A) a⁻¹ ht
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at hT
    exact he hT
  have hdN : d.val ∈ N := by
    have hn : d.val + n.val = 0 := by simpa [ha] using h
    rw [eq_neg_of_add_eq_zero_left hn]
    exact N.neg_mem n.property
  have hd : d.val = 0 := Submodule.disjoint_def.mp hint _ d.property hdN
  have hn : n.val = 0 := by simpa [ha, hd] using h
  exact Prod.ext ha (Prod.ext (Subtype.ext hd) (Subtype.ext hn))

private theorem exists_projection_leftInverse {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [Module.Finite ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (F : V →ₗ[ℂ] W) (hf : Function.Injective F) :
    ∃ P : W →L[ℂ] V, ∀ v : V, P (F v) = v := by
  let R := F.range
  let _ : CompleteSpace R := R.closed_of_finiteDimensional.completeSpace_coe
  let U := LinearEquiv.ofInjective F hf
  let P := U.symm.toLinearMap.toContinuousLinearMap.comp R.orthogonalProjectionOnto
  refine ⟨P, fun v => ?_⟩
  change U.symm (R.orthogonalProjectionOnto ((U v : R) : W)) = v
  rw [R.orthogonalProjectionOnto_mem_subspace_eq_self, U.symm_apply_apply]

set_option maxHeartbeats 3500000 in
/-- The sum of the seed line and the two eigenspaces has a bounded coordinate
map that extends to all form-domain vectors by orthogonal projection. -/
theorem exists_resonantCoordinateMap (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point))
    (outer : exteriorComponents (Ω : Set Point)) {s : ℝ} (seed : ThresholdSeed hΩ χ outer s) :
    ∃ P : H1 Ω →L[ℂ] ℂ × dirichletEigenspace Ω s × neumannEigenspace Ω s,
      ∀ (a : ℂ) (d : dirichletEigenspace Ω s) (n : neumannEigenspace Ω s),
        P (a • planeWaveH1 hΩ.2.2.1 seed.K + d.val + n.val) = (a, d, n) := by
  let D := dirichletEigenspace Ω s
  let N := neumannEigenspace Ω s
  let e := planeWaveH1 hΩ.2.2.1 seed.K
  let A := componentTrace χ outer
  let F : (ℂ × D × N) →ₗ[ℂ] H1 Ω := (LinearMap.toSpanSingleton ℂ (H1 Ω) e).coprod (D.subtype.coprod N.subtype)
  let _ : CompleteSpace (⊤ : Submodule ℂ (H1 Ω)) :=
    (isClosed_univ : IsClosed (Set.univ : Set (H1 Ω))).isComplete.completeSpace_coe
  let _ : Module.Finite ℂ D := finite_weakEigenspace (H10.isCompactOperator_value Ω hΩ.2.2.1 hΩ.2.2.2) s
  let _ : Module.Finite ℂ N := finite_weakEigenspace (formInclusion_isCompact ⊤ hΩ.2.2.1 hΩ.2.2.2) s
  have hDN : Disjoint D N := disjoint_dirichlet_neumannEigenspace hΩ.2.2.1 s
  have hf : Function.Injective F := injective_sum_of_trace D N A e hDN
    (fun d => componentTrace_of_mem_H10 χ outer d.property.1) seed.traceOutside
  obtain ⟨P, hP⟩ := exists_projection_leftInverse F hf
  refine ⟨P, fun a d n => ?_⟩
  rw [add_assoc]
  exact hP (a, d, n)

end PlanarEigenvalueComparison
