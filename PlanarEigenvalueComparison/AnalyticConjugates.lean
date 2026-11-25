module

public import PlanarEigenvalueComparison.AnalyticWaveMultiplier
public import PlanarEigenvalueComparison.PeriodLifts
public import PlanarEigenvalueComparison.WaveFlux
import Mathlib.Tactic.FinCases

/-! # A fixed bounded choice of an analytic first-order conjugate -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Filter Set TopologicalSpace
open scoped InnerProductSpace Topology

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

theorem firstOrderPair_zero_seed (hb : Bornology.IsBounded (Ω : Set Point)) (κ : ℝ) :
    FirstOrderPair κ (0 : H1 Ω) (planeWaveH1 hb (seedFrequency κ)) := by
  constructor
  · simp only [gradient_planeWaveH1, seedFrequency_apply_zero, map_zero, PiLp.zero_apply, smul_zero, add_zero]
  · simp only [gradient_planeWaveH1, seedFrequency_apply_one, Complex.ofReal_zero, mul_zero, zero_smul,
      map_zero, PiLp.zero_apply, smul_zero, add_zero]

set_option maxHeartbeats 2400000 in
theorem analyticAt_waveFluxField_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hb : Bornology.IsBounded (Ω : Set Point)) {k : X → ℝ} {u : X → H1 Ω} {x : X}
    (hk : AnalyticAt ℝ k x) (hu : AnalyticAt ℝ u x) : AnalyticAt ℝ (fun y => waveFluxField (k y) (u y)) x := by
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => L2 Ω)).symm.toContinuousLinearMap
  suffices h : AnalyticAt ℝ (fun y : X => fun i : Fin 2 => waveFluxField (k y) (u y) i) x from
    (T.analyticAt _).comp h
  let K (y : X) := -seedFrequency (k y)
  have hK : AnalyticAt ℝ K x :=
    ((analyticAt_seedFrequency (k x)).comp hk).neg
  have hM : AnalyticAt ℝ (mulPlaneWaveL2 Ω ∘ K) x :=
    AnalyticAt.comp (g := mulPlaneWaveL2 Ω) (f := K) (analyticAt_mulPlaneWaveL2 hb (K x)) hK
  have hD (i : Fin 2) : AnalyticAt ℝ (fun y => H1.gradient Ω (u y) i) x :=
    ((((PiLp.proj 2 (fun _ : Fin 2 => L2 Ω) i).comp (H1.gradient Ω)).restrictScalars ℝ).analyticAt _).comp hu
  have hV : AnalyticAt ℝ (fun y => H1.value Ω (u y)) x := (((H1.value Ω).restrictScalars ℝ).analyticAt _).comp hu
  have hC : AnalyticAt ℝ (fun y => Complex.I * (k y : ℂ)) x :=
    analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp hk)
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · change AnalyticAt ℝ (fun y => waveFluxField (k y) (u y) 0) x
    simpa only [waveFluxField_apply_zero, Function.comp_apply, K, Pi.add_apply, Pi.smul_apply'] using
      analyticAt_clmApply_complex hM ((hD 0).add (hC.smul hV))
  · change AnalyticAt ℝ (fun y => waveFluxField (k y) (u y) 1) x
    simpa only [waveFluxField_apply_one, Function.comp_apply, K] using analyticAt_clmApply_complex hM (hD 1)

/-- The normalized conjugate in the first-order system, extended linearly to
all form-domain vectors using the projected stream map. -/
def normalizedConjugate (hΩ : IsAdmissible Ω) (κ : ℝ) : H1 Ω →L[ℂ] H1 Ω :=
  (-Complex.I) • (mulPlaneWaveH1 hΩ.2.2.1 (seedFrequency κ)).comp ((normalizedStream hΩ).comp (waveFluxFieldCLM Ω κ))

theorem firstOrderPair_normalizedConjugate (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point))
    [Fintype (exteriorComponents (Ω : Set Point))] (outer : exteriorComponents (Ω : Set Point))
    {κ : ℝ} {u : H1 Ω} (hu : u ∈ helmholtzSolutions Ω (κ ^ 2))
    (hP : ∀ C, C ≠ outer → wavePeriod χ κ C u = 0) : FirstOrderPair κ u (normalizedConjugate hΩ κ u) := by
  have hAll (C : exteriorComponents (Ω : Set Point)) : wavePeriod χ κ C u = 0 := by
    by_cases hc : C = outer
    · subst C
      exact wavePeriod_outer_eq_zero hΩ χ outer hu hP
    · exact hP C hc
  obtain ⟨ψ, hψ⟩ := exists_stream_of_zeroFlux hΩ χ (waveFluxField_hasZeroDivergence hΩ.2.2.1 hu) hAll
  have hS := rotatedGradient_normalizedStream hΩ (show waveFluxField κ u ∈ (rotatedGradient Ω).range from ⟨ψ, hψ⟩)
  have h := firstOrderPair_of_stream hΩ.2.2.1 hS
  simpa only [normalizedConjugate, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, waveFluxFieldCLM_apply] using h

theorem analyticAt_normalizedConjugate_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hΩ : IsAdmissible Ω) {k : X → ℝ} {u : X → H1 Ω} {x : X}
    (hk : AnalyticAt ℝ k x) (hu : AnalyticAt ℝ u x) : AnalyticAt ℝ (fun y => normalizedConjugate hΩ (k y) (u y)) x := by
  let K := seedFrequency ∘ k
  let w (y : X) := waveFluxField (k y) (u y)
  let S := (normalizedStream hΩ).restrictScalars ℝ
  let F (y : X) := mulPlaneWaveH1 hΩ.2.2.1 (K y) (S (w y))
  have hw : AnalyticAt ℝ w x := analyticAt_waveFluxField_apply hΩ.2.2.1 hk hu
  have hK : AnalyticAt ℝ K x := (analyticAt_seedFrequency (k x)).comp hk
  have hS : AnalyticAt ℝ (S ∘ w) x := (S.analyticAt (w x)).comp hw
  have h : AnalyticAt ℝ F x := analyticAt_mulPlaneWaveH1_apply hΩ.2.2.1 hK hS
  have he : (fun y => normalizedConjugate hΩ (k y) (u y)) = (-Complex.I) • F := by
    funext y
    simp only [normalizedConjugate, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      waveFluxFieldCLM_apply, Pi.smul_apply, F, K, S, w, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  rw [he]
  exact h.const_smul (c := -Complex.I)

end PlanarEigenvalueComparison
