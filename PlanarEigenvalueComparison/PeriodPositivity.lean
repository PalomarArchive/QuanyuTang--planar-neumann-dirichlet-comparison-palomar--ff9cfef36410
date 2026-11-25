module

public import PlanarEigenvalueComparison.PeriodCompatibility
public import PlanarEigenvalueComparison.GluedWaveEnergy
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Invertibility of the row-scaled period matrix at the seed frequency -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Filter Matrix Set TopologicalSpace
open scoped InnerProductSpace Matrix Topology Classical

namespace PlanarEigenvalueComparison

variable {Ω M : Opens Point} [Fintype (exteriorComponents (Ω : Set Point))]
variable (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point)) (outer : exteriorComponents (Ω : Set Point))

def regularInnerPeriodMap (κ t : ℝ) (K : Point) : PeriodSpace outer →L[ℂ] PeriodSpace outer :=
  ∑ j : innerComponents outer, (PiLp.proj 2 (fun _ : innerComponents outer => ℂ) j).smulRight
    (elementaryRegularPeriod hΩ χ outer κ t K j.val)

theorem regularInnerPeriodMap_apply (κ t : ℝ) (K : Point) (a : PeriodSpace outer) :
    regularInnerPeriodMap hΩ χ outer κ t K a =
      ∑ j : innerComponents outer, a j • elementaryRegularPeriod hΩ χ outer κ t K j.val := by
  simp [regularInnerPeriodMap]

set_option maxHeartbeats 2500000 in
theorem regularInnerPeriodMap_center_apply {κ : ℝ} (hκ : 0 < κ) (K : Point) (a : PeriodSpace outer)
    (hzero : innerDirichletResidue hΩ χ outer κ K a = 0) :
    regularInnerPeriodMap hΩ χ outer κ κ K a = periodVector χ outer κ κ (regularInnerWave hΩ χ outer κ κ K a) := by
  let f (t : ℝ) := regularInnerPeriodMap hΩ χ outer κ t K a
  let g (t : ℝ) := periodVector χ outer κ t (regularInnerWave hΩ χ outer κ t K a)
  have hf : AnalyticAt ℝ f κ := by
    simp only [f, regularInnerPeriodMap_apply]
    apply analyticAt_finset_sum_apply
    intro j _
    let p (t : ℝ) : ℝ × Point := (t, K)
    let F (z : ℝ × Point) := elementaryPeriod hΩ χ outer κ z.1 z.2 j.val
    have hp : AnalyticAt ℝ p κ := analyticAt_id.prod analyticAt_const
    have hF : AnalyticAt ℝ F (p κ) := analyticAt_elementaryPeriod hΩ χ outer κ K j.val
    have hcomp : AnalyticAt ℝ (F ∘ p) κ := hF.comp hp
    exact (analyticAt_squareParameterSlope hκ hcomp).const_smul (c := a j)
  have hg : AnalyticAt ℝ g κ := analyticAt_periodVector hΩ χ outer analyticAt_id
    (analyticAt_regularInnerWave_parameter hΩ χ outer hκ K a) κ
  apply eq_at_of_eventuallyEq_punctured hf.continuousAt hg.continuousAt
  filter_upwards [self_mem_nhdsWithin (s := {κ}ᶜ)] with t ht
  have hv : scaledInnerWave hΩ χ outer κ κ K a = 0 := by
    have h := congrArg (fun x : dirichletEigenspace Ω (κ ^ 2) => (x : H1 Ω)) hzero
    change (∑ j : innerComponents outer, a j • elementaryScaledWave hΩ χ κ κ K j.val) = 0
    simpa only [innerDirichletResidue_apply, Submodule.coe_zero] using h
  have htκ : t ≠ κ := ht
  let δ : ℝ := (t ^ 2 - κ ^ 2)⁻¹
  let P (r : ℝ) (j : innerComponents outer) := elementaryPeriod hΩ χ outer κ r K j.val
  have hcancel : ∑ j : innerComponents outer, a j • elementaryPeriod hΩ χ outer κ κ K j.val = 0 := by
    have h := congrArg (periodVector χ outer κ κ) hv
    simpa only [scaledInnerWave, map_sum, map_smul, map_zero, elementaryPeriod] using h
  have hP : f t = δ • ((∑ j, a j • P t j) - ∑ j, a j • P κ j) := by
    calc
      _ = ∑ j, a j • (δ • (P t j - P κ j)) := by
        simp only [f, regularInnerPeriodMap_apply, elementaryRegularPeriod, squareParameterSlope_ne _ htκ, δ, P]
      _ = _ := by
        rw [← Finset.sum_sub_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_comm (a j) δ, smul_sub (a j)]
  have hg' : g t = δ • ∑ j, a j • P t j := by
    let v := scaledInnerWave hΩ χ outer κ t K a
    have hR : regularInnerWave hΩ χ outer κ t K a = δ • v := by
      rw [regularInnerWave, squareParameterSlope_ne _ htκ, hv, sub_zero]
    change periodVector χ outer κ t (regularInnerWave hΩ χ outer κ t K a) = _
    rw [hR, RCLike.real_smul_eq_coe_smul (K := ℂ) δ v, map_smul, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp only [v, scaledInnerWave, map_sum, map_smul, P, elementaryPeriod]
  change f t = g t
  rw [hP, show (∑ j, a j • P κ j) = 0 from hcancel, sub_zero, hg']

set_option maxHeartbeats 1700000 in
theorem inner_periodVector_seed {κ : ℝ} (a : PeriodSpace outer) (u : H1 Ω) :
    ⟪a, periodVector χ outer κ κ u⟫_ℂ = (((κ ^ 2 : ℝ) : ℂ) + 1) *
      (helmholtzForm Ω (κ ^ 2) (periodBoundaryLift hΩ χ outer (seedFrequency κ) 0 (fun j => a j)) u +
        (Complex.I * (κ : ℂ)) * boundaryCoordinateForm Ω 0
          (periodBoundaryLift hΩ χ outer (seedFrequency κ) 0 (fun j => a j)) u) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, periodVector_apply, wavePeriod_eq_basisForm hΩ χ, periodBoundaryLift,
    zero_smul, zero_add, map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

set_option maxHeartbeats 3600000 in
theorem positive_regularInnerPeriodMap (hΩM : Ω ≤ M) (hb : Bornology.IsBounded (M : Set Point))
    (hinside : exterior (outer : Set Point) ⊆ (M : Set Point))
    (hCb : ∀ C : exteriorComponents (Ω : Set Point), C ≠ outer → Bornology.IsBounded (C : Set Point))
    {κ : ℝ} (hκ : 0 < κ)
    (seed : ThresholdSeed hΩ χ outer (κ ^ 2)) (hseed : seed.K = seedFrequency κ)
    (hindex : NegativeIndexAtMost (helmholtzForm Ω (κ ^ 2)) (helmholtzSolutions Ω (κ ^ 2)) 1)
    (a : PeriodSpace outer) (hadj : (dirichletPeriodMap χ outer κ).adjoint a = 0) (ha : a ≠ 0) :
    0 < (⟪a, regularInnerPeriodMap hΩ χ outer κ κ (seedFrequency κ) a⟫_ℂ).re := by
  let K := seedFrequency κ
  let q := helmholtzForm Ω (κ ^ 2)
  let b := boundaryCoordinateForm Ω 0
  let c := allComponentCoefficients outer 0 (fun j => a j)
  let L := componentWaveLiftH1 χ outer c K hΩ.2.2.1
  let F := periodBoundaryLift hΩ χ outer K 0 (fun j => a j)
  let u := regularInnerWave hΩ χ outer κ κ K a
  let e := planeWaveH1 hΩ.2.2.1 K
  have hC : innerDirichletResidue hΩ χ outer κ K a = 0 := by rwa [innerDirichletResidue_seed_eq_adjoint]
  obtain ⟨hu, huF⟩ := regularInnerWave_center_solution_trace hΩ χ outer hκ K a hC
  have hFL : F - L ∈ H10 Ω := periodBoundaryLift_sub_componentWaveLift_mem_H10 hΩ χ outer K 0 (fun j => a j)
  have huL : u - L ∈ H10 Ω := by
    change u - F ∈ H10 Ω at huF
    have h := Submodule.add_mem (H10 Ω) huF hFL
    simpa only [sub_add_sub_cancel] using h
  have hb₀ (w : H1 Ω) (c' : exteriorComponents (Ω : Set Point) → ℂ)
      (hw : w - componentWaveLiftH1 χ outer c' K hΩ.2.2.1 ∈ H10 Ω) : b w u = 0 := by
    rw [show b w u = _ from boundaryCoordinateForm_componentWaveLift χ outer hb hΩ hΩM hinside hCb c' c K K 0 hw huL,
      sub_self, mul_zero, zero_mul]
  have hF₀ := hb₀ F c hFL
  have he₀ : b e u = 0 := by
    apply hb₀ e (fun _ => 1)
    rw [componentWaveLiftH1_one, show planeWaveH1 hΩ.2.2.1 K = e from rfl, sub_self]
    exact Submodule.zero_mem _
  have heU : q e u = 0 := by rw [show q e u = _ from helmholtzForm_at_seed_left hΩ.2.2.1 κ u, he₀, mul_zero]
  have huS : u ∈ seedComplement hΩ (s := κ ^ 2) seed.K := by
    rw [hseed]
    exact ⟨hu, heU⟩
  obtain ⟨hn, hnull⟩ := threshold_seedCone hΩ χ outer (sq_nonneg κ) seed hindex
  have hnon : 0 ≤ (q u u).re := hn u huS
  have hpos : 0 < (q u u).re := by
    by_contra! hn'
    have hre : (q u u).re = 0 := le_antisymm hn' hnon
    have him := congrArg Complex.im ((helmholtzForm_isSymm Ω (κ ^ 2)).eq u u)
    change -(q u u).im = (q u u).im at him
    have hzero : q u u = 0 := Complex.ext (by simpa only [Complex.zero_re] using hre) (by simp; linarith)
    obtain ⟨α, d, n, h⟩ := hnull u huS hzero
    rw [hseed] at h
    let A := componentTrace χ outer
    have hA : A u = 0 := by
      rw [show A u = _ from componentTrace_componentWaveLift hΩ χ outer c K huL]
      simp [c]
    have hD : A d.val = 0 := componentTrace_of_mem_H10 χ outer d.property.1
    have heq := congrArg A h
    change A u = A (α • e + d.val + n.val) at heq
    rw [hA, map_add, map_add, map_smul, hD, add_zero] at heq
    have hα : α = 0 := by
      by_contra hα
      have haN : α • A e ∈ (neumannEigenspace Ω (κ ^ 2)).map A := by
        rw [eq_neg_of_add_eq_zero_left heq.symm]
        exact Submodule.neg_mem _ (Submodule.mem_map_of_mem n.property)
      have heN := Submodule.smul_mem ((neumannEigenspace Ω (κ ^ 2)).map A) α⁻¹ haN
      rw [smul_smul, inv_mul_cancel₀ hα, one_smul] at heN
      exact seed.traceOutside (hseed.symm ▸ heN)
    have hnA : A n.val = 0 := by simpa [hα] using heq.symm
    have hn₀ := eq_zero_of_component_cauchy hΩ χ outer (sq_nonneg κ) n.property
      ((componentTrace_eq_zero_iff χ outer _).mp hnA)
    have hu₀ : u = d.val := by simpa [hα, hn₀] using h
    have hL : L ∈ H10 Ω := by
      rw [show L = u - (u - L) by abel]
      exact Submodule.sub_mem _ (hu₀.symm ▸ d.property.1) huL
    have hc := componentWaveLiftH1_coefficient_eq_zero hΩ χ outer K c hL
    apply ha
    apply PiLp.ext
    intro j
    simpa [c] using congrFun hc j.val
  have hqF : q F u = q u u := by
    have ht : q (u - F) u = 0 := hu _ huF
    rwa [map_sub, LinearMap.sub_apply, sub_eq_zero, eq_comm] at ht
  rw [regularInnerPeriodMap_center_apply hΩ χ outer hκ K a hC, inner_periodVector_seed hΩ χ outer,
    show boundaryCoordinateForm Ω 0 F u = 0 from hF₀, mul_zero, add_zero,
    show helmholtzForm Ω (κ ^ 2) F u = _ from hqF, ← Complex.ofReal_one, ← Complex.ofReal_add]
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
    (mul_pos (show 0 < κ ^ 2 + 1 by positivity) hpos)

set_option maxHeartbeats 2300000 in
private theorem sum_scaledPeriodColumn_seed (κ : ℝ) (a : PeriodSpace outer) :
    (∑ j : innerComponents outer, a j • scaledPeriodColumn hΩ χ outer κ κ (seedFrequency κ) j.val) =
      let B := dirichletPeriodMap χ outer κ
      B (B.adjoint a) + B.rangeᗮ.starProjection (regularInnerPeriodMap hΩ χ outer κ κ (seedFrequency κ) a) := by
  let B := dirichletPeriodMap χ outer κ
  let C := innerDirichletResidue hΩ χ outer κ (seedFrequency κ)
  have hf : B (C a) = ∑ j : innerComponents outer,
      a j • elementaryPeriod hΩ χ outer κ κ (seedFrequency κ) j.val := by
    change periodVector χ outer κ κ ((C a : dirichletEigenspace Ω (κ ^ 2)) : H1 Ω) = _
    rw [innerDirichletResidue_apply, map_sum]
    simp only [map_smul, elementaryPeriod]
  dsimp only
  rw [← innerDirichletResidue_seed_eq_adjoint hΩ χ outer κ, show B (C a) = _ from hf, regularInnerPeriodMap_apply]
  simp only [scaledPeriodColumn, smul_add, Finset.sum_add_distrib, map_sum, map_smul]
  apply congrArg₂ (· + ·) _ rfl
  apply Finset.sum_congr rfl
  intro j _
  rw [B.range.starProjection_eq_self_iff.mpr (elementaryPeriod_at_resonance_mem_range hΩ χ outer κ (seedFrequency κ) j.val)]

/-- The compatible inner data give an invertible scaled period matrix at the seed. -/
theorem scaledPeriodMatrix_det_ne_zero_seed (hΩM : Ω ≤ M) (hb : Bornology.IsBounded (M : Set Point))
    (hinside : exterior (outer : Set Point) ⊆ (M : Set Point))
    (hCb : ∀ C : exteriorComponents (Ω : Set Point), C ≠ outer → Bornology.IsBounded (C : Set Point))
    {κ : ℝ} (hκ : 0 < κ) (seed : ThresholdSeed hΩ χ outer (κ ^ 2)) (hseed : seed.K = seedFrequency κ)
    (hindex : NegativeIndexAtMost (helmholtzForm Ω (κ ^ 2)) (helmholtzSolutions Ω (κ ^ 2)) 1) :
    (scaledPeriodMatrix hΩ χ outer κ κ (seedFrequency κ)).det ≠ 0 := by
  classical
  let B := dirichletPeriodMap χ outer κ
  let F := regularInnerPeriodMap hΩ χ outer κ κ (seedFrequency κ)
  let A := B.comp B.adjoint + B.rangeᗮ.starProjection.comp F
  let m := scaledPeriodMatrix hΩ χ outer κ κ (seedFrequency κ)
  have hA : IsUnit A := isUnit_periodAtPole B F
    (positive_regularInnerPeriodMap hΩ χ outer hΩM hb hinside hCb hκ seed hseed hindex)
  have hAm (a : innerComponents outer → ℂ) (j : innerComponents outer) :
      (A (WithLp.toLp 2 a) : PeriodSpace outer) j = (m *ᵥ a) j := by
    change (B (B.adjoint (WithLp.toLp 2 a)) + B.rangeᗮ.starProjection (F (WithLp.toLp 2 a))) j = _
    rw [← sum_scaledPeriodColumn_seed hΩ χ outer κ (WithLp.toLp 2 a)]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, m, scaledPeriodMatrix, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hm : Function.Injective m.mulVec := by
    intro a b hab
    have ht : A (WithLp.toLp 2 a) = A (WithLp.toLp 2 b) := by
      apply PiLp.ext
      intro j
      rw [hAm, hAm, hab]
    exact WithLp.toLp_injective 2 ((ContinuousLinearMap.isUnit_iff_bijective.mp hA).1 ht)
  exact isUnit_iff_ne_zero.mp (m.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hm))

end PlanarEigenvalueComparison
