module

public import PlanarEigenvalueComparison.FourierKernel
public import PlanarEigenvalueComparison.FourierMassSynthesis
public import PlanarEigenvalueComparison.SmoothAmplitudes
public import PlanarEigenvalueComparison.FinitePointForms
import Mathlib.Tactic.Linarith

/-! # The exact lower bound for the Fourier–resolvent point matrices -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 6

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point} {s : ℝ}

private abbrev FourierFeatures (Ω : Opens Point) := WithLp 2 (L2 Ω × FourierMassSpace Ω)

private def fourierFeature (hb : Bornology.IsBounded (Ω : Set Point)) (hs : 0 < s)
    (η : (lowFrequencies s : Set Point)) : FourierFeatures Ω :=
  WithLp.toLp 2 (H1.value Ω (planeWaveH1 hb (angularFrequency η)), fourierMassFeature hb hs η)

private theorem continuous_fourierFeature (hb : Bornology.IsBounded (Ω : Set Point)) (hs : 0 < s) :
    Continuous (fourierFeature hb hs) := by
  have hc : Continuous (fun _ : Point => (2 * Real.pi : ℝ)) := continuous_const
  have hk : Continuous angularFrequency := hc.smul continuous_id
  exact (WithLp.prodContinuousLinearEquiv 2 ℂ (L2 Ω) (FourierMassSpace Ω)).symm.continuous.comp
    (((continuous_value_planeWaveH1 hb).comp (hk.comp continuous_subtype_val)).prodMk (continuous_fourierMassFeature hb hs))

private def fourierFeaturesForm (Ω : Opens Point) (s : ℝ) : SesqForm (FourierFeatures Ω) :=
  let A := (WithLp.fstL 2 ℂ (L2 Ω) (FourierMassSpace Ω)).toLinearMap
  let B := (WithLp.sndL 2 ℂ (L2 Ω) (FourierMassSpace Ω)).toLinearMap
  ((innerₛₗ ℂ).comp A).compl₂ ((dirichletResolventOnValues Ω s).toLinearMap.comp A) +
    ((innerₛₗ ℂ).comp B).compl₂ B

private theorem fourierFeaturesForm_apply (u v : FourierFeatures Ω) : fourierFeaturesForm Ω s u v =
    ⟪u.fst, dirichletResolventOnValues Ω s v.fst⟫_ℂ + ⟪u.snd, v.snd⟫_ℂ := rfl

private theorem continuous_fourierFeaturesForm_diag (Ω : Opens Point) (s : ℝ) :
    Continuous (fun u => (fourierFeaturesForm Ω s u u).re) := by
  simp_rw [fourierFeaturesForm_apply]
  let a := WithLp.continuous_fst 2 (L2 Ω) (FourierMassSpace Ω)
  let b := WithLp.continuous_snd 2 (L2 Ω) (FourierMassSpace Ω)
  exact Complex.continuous_re.comp ((a.inner ((dirichletResolventOnValues Ω s).continuous.comp a)).add (b.inner b))

private theorem fourierFeaturesForm_feature (hb : Bornology.IsBounded (Ω : Set Point)) (hs : 0 < s)
    (η ζ : (lowFrequencies s : Set Point)) :
    fourierFeaturesForm Ω s (fourierFeature hb hs η) (fourierFeature hb hs ζ) =
      fourierResolventKernel hb s (angularFrequency η) (angularFrequency ζ) := by
  rw [fourierFeaturesForm_apply]
  change _ + ⟪fourierMassFeature hb hs η, fourierMassFeature hb hs ζ⟫_ℂ = _
  rw [inner_fourierMassFeature hb hs]
  rfl

private def fourierFeatureIntegrand (hb : Bornology.IsBounded (Ω : Set Point)) (hs : 0 < s)
    (φ : 𝓓(lowFrequencies s, ℂ)) : Point → FourierFeatures Ω :=
  supportedSynthesisIntegrand (fourierFeature hb hs) (testAmplitude φ)

private theorem integrable_fourierFeatureIntegrand (hb : Bornology.IsBounded (Ω : Set Point)) (hs : 0 < s)
    (φ : 𝓓(lowFrequencies s, ℂ)) : Integrable (fourierFeatureIntegrand hb hs φ) :=
  integrable_supportedSynthesisIntegrand (continuous_fourierFeature hb hs)
    (continuous_testAmplitude φ) (hasCompactSupport_testAmplitude φ) (tsupport_testAmplitude_subset φ)

set_option maxHeartbeats 900000 in
private def fourierFeatureSynthesis (hb : Bornology.IsBounded (Ω : Set Point)) (hs : 0 < s) :
    𝓓(lowFrequencies s, ℂ) →ₗ[ℂ] FourierFeatures Ω where
  toFun φ := ∫ η, fourierFeatureIntegrand hb hs φ η
  map_add' φ ψ := by
    have he : fourierFeatureIntegrand hb hs (φ + ψ) = fun η =>
        fourierFeatureIntegrand hb hs φ η + fourierFeatureIntegrand hb hs ψ η := by
      funext η
      by_cases hη : η ∈ (lowFrequencies s : Set Point)
      · simp [fourierFeatureIntegrand, supportedSynthesisIntegrand, hη, testAmplitude, mul_add, add_smul]
      · simp [fourierFeatureIntegrand, supportedSynthesisIntegrand, hη]
    rw [he, integral_add (integrable_fourierFeatureIntegrand hb hs φ) (integrable_fourierFeatureIntegrand hb hs ψ)]
  map_smul' c φ := by
    have he : fourierFeatureIntegrand hb hs (c • φ) = fun η => c • fourierFeatureIntegrand hb hs φ η := by
      funext η
      by_cases hη : η ∈ (lowFrequencies s : Set Point)
      · simp [fourierFeatureIntegrand, supportedSynthesisIntegrand, hη, testAmplitude, smul_smul,
          smul_eq_mul, mul_left_comm]
      · simp [fourierFeatureIntegrand, supportedSynthesisIntegrand, hη]
    rw [he, integral_smul, RingHom.id_apply]

set_option maxHeartbeats 1100000 in
private theorem fst_fourierFeatureSynthesis (hb : Bornology.IsBounded (Ω : Set Point)) (hs : 0 < s)
    (φ : 𝓓(lowFrequencies s, ℂ)) : (fourierFeatureSynthesis hb hs φ).fst =
      (weightedFourierRestriction hb s).adjoint (testValueLinear (lowFrequencies s) φ) := by
  let F := WithLp.fstL 2 ℂ (L2 Ω) (FourierMassSpace Ω)
  change F (∫ η, fourierFeatureIntegrand hb hs φ η) = _
  rw [← F.integral_comp_comm (integrable_fourierFeatureIntegrand hb hs φ),
    weightedFourierRestriction_adjoint_test, fourierSynthesis]
  apply integral_congr_ae
  filter_upwards with η
  by_cases hη : η ∈ (lowFrequencies s : Set Point)
  · rw [fourierFeatureIntegrand, supportedSynthesisIntegrand, dif_pos hη, map_smul]
    rfl
  · simp [fourierFeatureIntegrand, supportedSynthesisIntegrand, hη, φ.zero_on_compl hη]

private theorem snd_fourierFeatureSynthesis (hb : Bornology.IsBounded (Ω : Set Point)) (hs : 0 < s)
    (φ : 𝓓(lowFrequencies s, ℂ)) : (fourierFeatureSynthesis hb hs φ).snd = fourierMassSynthesis hb hs φ := by
  let F := WithLp.sndL 2 ℂ (L2 Ω) (FourierMassSpace Ω)
  change F (∫ η, fourierFeatureIntegrand hb hs φ η) = _
  rw [← F.integral_comp_comm (integrable_fourierFeatureIntegrand hb hs φ), fourierMassSynthesis]
  apply integral_congr_ae
  filter_upwards with η
  by_cases hη : η ∈ (lowFrequencies s : Set Point)
  · rw [fourierFeatureIntegrand, supportedSynthesisIntegrand, dif_pos hη, supportedSynthesisIntegrand, dif_pos hη,
      map_smul]
    rfl
  · simp [fourierFeatureIntegrand, supportedSynthesisIntegrand, hη]

set_option maxHeartbeats 1500000 in
private theorem fourierFeaturesForm_synthesis_diag_le (hb : Bornology.IsBounded (Ω : Set Point)) (hs : 0 < s)
    (φ : 𝓓(lowFrequencies s, ℂ)) :
    (fourierFeaturesForm Ω s (fourierFeatureSynthesis hb hs φ) (fourierFeatureSynthesis hb hs φ)).re ≤
      (fourierAmplitudeForm hb s (testValueLinear (lowFrequencies s) φ) (testValueLinear (lowFrequencies s) φ)).re := by
  rw [fourierFeaturesForm_apply, fst_fourierFeatureSynthesis, snd_fourierFeatureSynthesis, fourierAmplitudeForm_diag]
  let m := fourierMassSynthesis hb hs φ
  let a := testValueLinear (lowFrequencies s) φ
  have hm : (⟪m, m⟫_ℂ).re = ‖m‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) m).symm
  have ha : (⟪a, a⟫_ℂ).re = ‖a‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) a).symm
  let r := (⟪(weightedFourierRestriction hb s).adjoint a,
    dirichletResolventOnValues Ω s ((weightedFourierRestriction hb s).adjoint a)⟫_ℂ).re
  rw [Complex.add_re, Complex.add_re]
  change r + (⟪m, m⟫_ℂ).re ≤ (⟪a, a⟫_ℂ).re + r
  rw [hm, ha]
  exact (add_le_add le_rfl (norm_sq_fourierMassSynthesis_le hb hs φ)).trans_eq (add_comm _ _)

set_option maxHeartbeats 1900000 in
/-- On any dense subset of the Fourier disk there is a finite point matrix
whose negative index is at least the strictly lower Dirichlet count. -/
theorem exists_negative_fourierResolventPointMatrix (hb : Bornology.IsBounded (Ω : Set Point))
    (hLip : HasLipschitzBoundary (Ω : Set Point)) (hs : 0 < s) (hreg : dirichletEigenspace Ω s = ⊥)
    {U : Set (lowFrequencies s : Set Point)} (hU : Dense U) :
    ∃ (J : Finset U) (V : Submodule ℂ (J → ℂ)), Module.Finite ℂ V ∧
      NegativeOn (pointMatrixForm (fourierResolventKernel hb s) (fun j : J => angularFrequency j.val.val.val)) V ∧
      Module.finrank ℂ V = Module.finrank ℂ (eigenvalueSubspaceLT (H10 Ω) s) := by
  obtain ⟨φ, hφ⟩ := exists_negativeFourierSmoothFamily hb hLip hreg
  let T := fourierFeatureSynthesis hb hs
  let A := testValueLinear (lowFrequencies s)
  let Q := fourierFeaturesForm Ω s
  have hneg : NegativeFamily Q (fun i => T (φ i)) := by
    intro c hc
    let ψ := ∑ i, c i • φ i
    have he : T ψ = ∑ i, c i • T (φ i) := by simp [ψ, map_sum, map_smul]
    have he' : A ψ = ∑ i, c i • A (φ i) := by simp [ψ, map_sum, map_smul]
    rw [← he]
    apply lt_of_le_of_lt (fourierFeaturesForm_synthesis_diag_le hb hs ψ)
    change (fourierAmplitudeForm hb s (A ψ) (A ψ)).re < 0
    rw [he']
    exact hφ c hc
  have hmem (i : Fin (Module.finrank ℂ (eigenvalueSubspaceLT (H10 Ω) s))) :
      T (φ i) ∈ (Submodule.span ℂ (fourierFeature hb hs '' U)).topologicalClosure :=
    supportedSynthesis_mem_closedSpan (continuous_fourierFeature hb hs) hU (continuous_testAmplitude (φ i))
      (hasCompactSupport_testAmplitude (φ i)) (tsupport_testAmplitude_subset (φ i))
  obtain ⟨J, V, hV, hn, hd⟩ := exists_negative_pointMatrix_of_closedSpan Q
    (continuous_fourierFeaturesForm_diag Ω s) (fourierFeature hb hs) hmem hneg
  refine ⟨J, V, hV, ?_, by simpa using hd⟩
  have he : (fun a b : (lowFrequencies s : Set Point) => Q (fourierFeature hb hs a) (fourierFeature hb hs b)) =
      (fun a b : (lowFrequencies s : Set Point) => fourierResolventKernel hb s (angularFrequency a.val) (angularFrequency b.val)) :=
    funext fun a => funext fun b => fourierFeaturesForm_feature hb hs a b
  rw [he] at hn
  exact hn

end PlanarEigenvalueComparison
