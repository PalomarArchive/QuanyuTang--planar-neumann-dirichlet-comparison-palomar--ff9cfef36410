module

public import PlanarEigenvalueComparison.ScaledDirichletLift
public import PlanarEigenvalueComparison.OuterCauchy
public import PlanarEigenvalueComparison.WaveFluxBasic
public import PlanarEigenvalueComparison.AnalyticPlaneWaves
public import PlanarEigenvalueComparison.PeriodScaling
public import PlanarEigenvalueComparison.AnalyticPeriods
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Component lifts and their periods near a Dirichlet energy -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 6

open Filter Set TopologicalSpace
open scoped InnerProductSpace Topology Classical

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

/-- The frequencies are parametrized by the wave number, whose square is the energy. -/
def seedFrequencyLinear : ℝ →L[ℝ] Point :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)

theorem analyticAt_seedFrequency (t : ℝ) : AnalyticAt ℝ seedFrequency t := by
  let L := seedFrequencyLinear
  have h (x : ℝ) : L x = seedFrequency x := by
    ext i
    by_cases hi : i = 0 <;> simp [L, seedFrequencyLinear, seedFrequency, EuclideanSpace.single, PiLp.single_apply, hi]
  simpa only [show (L : ℝ → Point) = seedFrequency from funext h] using L.analyticAt t

/-- The bounded complementary components, indexed as a subtype of all components. -/
abbrev innerComponents (outer : exteriorComponents (Ω : Set Point)) :=
  {C : exteriorComponents (Ω : Set Point) // C ≠ outer}

/-- The coefficient and period space, with its Euclidean inner product. -/
abbrev PeriodSpace (outer : exteriorComponents (Ω : Set Point)) := EuclideanSpace ℂ (innerComponents outer)

variable [Fintype (exteriorComponents (Ω : Set Point))]
variable (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point))
variable (outer : exteriorComponents (Ω : Set Point))

/-- A lift with one nonzero component wave in its trace. -/
def componentBasisWave (C : exteriorComponents (Ω : Set Point)) (K : Point) : H1 Ω :=
  cutComponent χ C (planeWaveH1 hΩ.2.2.1 K)

theorem analyticAt_componentBasisWave (C : exteriorComponents (Ω : Set Point)) (K : Point) :
    AnalyticAt ℝ (componentBasisWave hΩ χ C) K :=
  (((cutComponent χ C).restrictScalars ℝ).analyticAt _).comp (analyticAt_planeWaveH1 hΩ.2.2.1 K)

theorem componentBasisWave_seed_mul (C : exteriorComponents (Ω : Set Point)) (t : ℝ) :
    componentBasisWave hΩ χ C (seedFrequency t) = mulPlaneWaveH1 hΩ.2.2.1 (seedFrequency t) (χ.sobolev Ω C) := by
  apply H1.value_injective Ω
  rw [value_mulPlaneWaveH1]
  apply MeasureTheory.Lp.ext
  filter_upwards [value_cutComponent_ae χ C (planeWaveH1 hΩ.2.2.1 (seedFrequency t)),
    value_planeWaveH1_ae hΩ.2.2.1 (seedFrequency t), χ.value_sobolev_ae Ω C,
    mulPlaneWaveL2_ae (seedFrequency t) (H1.value Ω (χ.sobolev Ω C))] with x hx hp hχ hm
  change H1.value Ω (cutComponent χ C (planeWaveH1 hΩ.2.2.1 (seedFrequency t))) x = _
  rw [hx, hp, hm, hχ, mul_comm]

theorem wavePeriod_eq_basisForm (C : exteriorComponents (Ω : Set Point)) (t : ℝ) (u : H1 Ω) :
    wavePeriod χ t C u = helmholtzForm Ω (t ^ 2) (componentBasisWave hΩ χ C (seedFrequency t)) u +
      (Complex.I * (t : ℂ)) * boundaryCoordinateForm Ω 0 (componentBasisWave hΩ χ C (seedFrequency t)) u := by
  rw [componentBasisWave_seed_mul hΩ χ C t, wavePeriod_eq_helmholtzForm]

/-- All inner periods, multiplied by the fixed factor `κ² + 1` that
converts the mass pairing at resonance to the form-domain inner product. -/
def periodVector (κ t : ℝ) : H1 Ω →L[ℂ] PeriodSpace outer := by
  classical
  exact (((κ ^ 2 : ℝ) : ℂ) + 1) • ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : innerComponents outer => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun C : innerComponents outer => wavePeriodCLM χ t C.val))

theorem periodVector_apply (κ t : ℝ) (u : H1 Ω) (C : innerComponents outer) :
    periodVector χ outer κ t u C = (((κ ^ 2 : ℝ) : ℂ) + 1) * wavePeriod χ t C.val u := by
  change (((κ ^ 2 : ℝ) : ℂ) + 1) * wavePeriodCLM χ t C.val u = _
  rw [wavePeriodCLM_apply]

set_option maxHeartbeats 1700000 in
include hΩ in
theorem analyticAt_periodVector {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {t : X → ℝ} {u : X → H1 Ω} {x : X} (ht : AnalyticAt ℝ t x) (hu : AnalyticAt ℝ u x) (κ : ℝ) :
    AnalyticAt ℝ (fun y => periodVector χ outer κ (t y) (u y)) x := by
  classical
  let E : (innerComponents outer → ℂ) →L[ℝ] PeriodSpace outer :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : innerComponents outer => ℂ)).symm.toContinuousLinearMap
  suffices he : AnalyticAt ℝ (fun y : X => fun C : innerComponents outer => periodVector χ outer κ (t y) (u y) C) x from
    (E.analyticAt _).comp he
  apply analyticAt_pi_iff.mpr
  intro C
  simp only [periodVector_apply, wavePeriod_eq_basisForm hΩ χ]
  let f := fun y => componentBasisWave hΩ χ C.val (seedFrequency (t y))
  have hf : AnalyticAt ℝ f x := (analyticAt_componentBasisWave hΩ χ C.val _).comp
    ((analyticAt_seedFrequency (t x)).comp ht)
  have hc : AnalyticAt ℝ (fun y => Complex.I * (t y : ℂ)) x :=
    analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp ht)
  have ha : AnalyticAt ℝ (fun y => helmholtzForm Ω (t y ^ 2) (f y) (u y)) x :=
    analyticAt_helmholtzForm (ht.pow 2) hf hu
  exact analyticAt_const.mul (ha.add (hc.mul (analyticAt_boundaryCoordinateForm 0 hf hu)))

/-- The scaled elementary lift at the real wave number `t`. -/
def elementaryScaledWave (κ t : ℝ) (K : Point) (C : exteriorComponents (Ω : Set Point)) : H1 Ω :=
  scaledDirichletLift Ω (κ ^ 2) (t ^ 2) (componentBasisWave hΩ χ C K)

include hΩ in
private theorem eventually_reducedShift_isUnit (κ : ℝ) : ∀ᶠ t : ℝ in 𝓝 κ,
    IsUnit (shiftedGram (reducedInclusion (formInclusion (H10 Ω)) (((κ ^ 2 : ℝ) : ℂ) + 1)) (((t ^ 2 : ℝ) : ℂ) + 1)) := by
  have hc : (((κ ^ 2 : ℝ) : ℂ) + 1) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    positivity
  have h := eventually_isUnit_reducedShiftedGram (H10.isCompactOperator_value Ω hΩ.2.2.1 hΩ.2.2.2) hc
  have he : Continuous (fun t : ℝ => ((t ^ 2 : ℝ) : ℂ) + 1) :=
    (Complex.continuous_ofReal.comp (continuous_id.pow 2)).add continuous_const
  exact he.continuousAt h

set_option maxHeartbeats 950000 in
theorem elementaryScaledWave_eventually_solution (κ : ℝ) (K : Point) (C : exteriorComponents (Ω : Set Point)) :
    ∀ᶠ t : ℝ in 𝓝 κ, elementaryScaledWave hΩ χ κ t K C ∈ helmholtzSolutions Ω (t ^ 2) := by
  refine (eventually_reducedShift_isUnit hΩ κ).mono ?_
  intro t ht
  exact scaledDirichletLift_mem_solution (sq_nonneg κ) ht (componentBasisWave hΩ χ C K)

set_option maxHeartbeats 1600000 in
theorem analyticAt_elementaryScaledWave (κ : ℝ) (K : Point) (C : exteriorComponents (Ω : Set Point)) :
    AnalyticAt ℝ (fun x : ℝ × Point => elementaryScaledWave hΩ χ κ x.1 x.2 C) (κ, K) := by
  let p (x : ℝ × Point) : Point := x.2
  let F := componentBasisWave hΩ χ C
  have hs : AnalyticAt ℝ (fun x : ℝ × Point => x.1 ^ 2) (κ, K) :=
    ((ContinuousLinearMap.fst ℝ ℝ Point).analyticAt _).pow 2
  have hp : AnalyticAt ℝ p (κ, K) := (ContinuousLinearMap.snd ℝ ℝ Point).analyticAt _
  have hF : AnalyticAt ℝ F (p (κ, K)) := analyticAt_componentBasisWave hΩ χ C K
  have hpF : AnalyticAt ℝ (F ∘ p) (κ, K) := hF.comp hp
  change AnalyticAt ℝ (fun x : ℝ × Point => scaledDirichletLift Ω (κ ^ 2) (x.1 ^ 2) ((F ∘ p) x)) (κ, K)
  exact analyticAt_scaledDirichletLift hs hpF (eventually_reducedShift_isUnit hΩ κ).self_of_nhds

theorem elementaryScaledWave_residue_mem (κ : ℝ) (K : Point) (C : exteriorComponents (Ω : Set Point)) :
    elementaryScaledWave hΩ χ κ κ K C ∈ dirichletEigenspace Ω (κ ^ 2) :=
  scaledDirichletLift_residue_mem (H10.isCompactOperator_value Ω hΩ.2.2.1 hΩ.2.2.2) (sq_nonneg κ) _

theorem elementaryScaledWave_trace (κ t : ℝ) (K : Point) (C : exteriorComponents (Ω : Set Point)) :
    elementaryScaledWave hΩ χ κ t K C - ((t ^ 2 - κ ^ 2 : ℝ) : ℂ) • componentBasisWave hΩ χ C K ∈ H10 Ω :=
  scaledDirichletLift_trace _ _ _

/-- The inner period map restricted to the resonant Dirichlet eigenspace. -/
def dirichletPeriodMap (κ : ℝ) : dirichletEigenspace Ω (κ ^ 2) →L[ℂ] PeriodSpace outer :=
  (periodVector χ outer κ κ).domRestrict (dirichletEigenspace Ω (κ ^ 2))

/-- The scaled extension of one component, with its residue at the base point. -/
def elementaryPeriod (κ t : ℝ) (K : Point) (C : exteriorComponents (Ω : Set Point)) : PeriodSpace outer :=
  periodVector χ outer κ t (elementaryScaledWave hΩ χ κ t K C)

theorem elementaryPeriod_at_resonance_mem_range (κ : ℝ) (K : Point) (C : exteriorComponents (Ω : Set Point)) :
    elementaryPeriod hΩ χ outer κ κ K C ∈ (dirichletPeriodMap χ outer κ).range :=
  ⟨⟨_, elementaryScaledWave_residue_mem hΩ χ κ K C⟩, rfl⟩

theorem analyticAt_elementaryPeriod (κ : ℝ) (K : Point) (C : exteriorComponents (Ω : Set Point)) :
    AnalyticAt ℝ (fun x : ℝ × Point => elementaryPeriod hΩ χ outer κ x.1 x.2 C) (κ, K) :=
  analyticAt_periodVector hΩ χ outer ((ContinuousLinearMap.fst ℝ ℝ Point).analyticAt _) (analyticAt_elementaryScaledWave hΩ χ κ K C) κ

end PlanarEigenvalueComparison
