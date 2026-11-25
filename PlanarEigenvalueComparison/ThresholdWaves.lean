module

public import PlanarEigenvalueComparison.PoleCancellation
public import PlanarEigenvalueComparison.DenseWaveContradiction

/-! # The dense resonant family and the contradiction at index one -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Filter Set TopologicalSpace
open scoped Matrix Topology Classical

namespace PlanarEigenvalueComparison

variable {Ω M : Opens Point} [Fintype (exteriorComponents (Ω : Set Point))]
variable (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point)) (outer : exteriorComponents (Ω : Set Point))

set_option maxHeartbeats 3200000 in
/-- At a frequency where the scaled solution has zero residue, recover a
solution with the required traces and no inner periods at the threshold. -/
theorem exists_boundaryWave_of_center_eq_zero {κ : ℝ} (hκ : 0 < κ) (K : Point)
    (hdet : (scaledPeriodMatrix hΩ χ outer κ κ K).det ≠ 0)
    (hzero : scaledZeroPeriodWave hΩ χ outer κ κ K = 0) :
    ∃ (w : BoundaryWave hΩ χ outer (κ ^ 2) K) (g : H1 Ω), w.coefficient outer = 1 ∧ FirstOrderPair κ w.field g := by
  let f (t : ℝ) := scaledZeroPeriodWave hΩ χ outer κ t K
  let c (t : ℝ) := zeroPeriodCoefficients hΩ χ outer κ t K
  let u := squareParameterSlope f κ
  let F (t : ℝ) := periodBoundaryLift hΩ χ outer K 1 (c t)
  have hf := analyticAt_scaledZeroPeriodWave_parameter hΩ χ outer hκ K hdet
  have hu : AnalyticAt ℝ u κ := analyticAt_squareParameterSlope hκ hf
  have hF : AnalyticAt ℝ F κ := by
    apply AnalyticAt.add analyticAt_const
    apply analyticAt_finset_sum_apply
    intro j _
    exact (analyticAt_zeroPeriodCoefficients_parameter hΩ χ outer hκ K hdet j).smul analyticAt_const
  have hh : ∀ᶠ t : ℝ in 𝓝[≠] κ,
      u t ∈ helmholtzSolutions Ω (t ^ 2) ∧ u t - F t ∈ H10 Ω ∧ periodVector χ outer κ t (u t) = 0 := by
    filter_upwards [self_mem_nhdsWithin (s := {κ}ᶜ), eventually_sq_ne_of_pos hκ,
      (scaledZeroPeriodWave_eventually_solution hΩ χ outer κ K).filter_mono nhdsWithin_le_nhds,
      (scaledZeroPeriodWave_eventually_periods hΩ χ outer hκ K hdet).filter_mono nhdsWithin_le_nhds]
      with t ht hs htSol htFlux
    let δ : ℂ := ((t ^ 2 - κ ^ 2 : ℝ) : ℂ)
    have hδ : δ ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hs)
    have hut : u t = δ⁻¹ • f t := by
      change squareParameterSlope f κ t = _
      rw [squareParameterSlope_ne _ (show t ≠ κ from ht), show f κ = 0 from hzero, sub_zero,
        RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact congrArg (fun z : ℂ => z • f t) (Complex.ofReal_inv _)
    rw [hut]
    refine ⟨Submodule.smul_mem _ _ htSol, ?_, by rw [map_smul, htFlux, smul_zero]⟩
    have h := Submodule.smul_mem (H10 Ω) δ⁻¹ (scaledZeroPeriodWave_trace_basis hΩ χ outer κ t K)
    change δ⁻¹ • (f t - δ • F t) ∈ H10 Ω at h
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ hδ, one_smul] at h
  have hsol : u κ ∈ helmholtzSolutions Ω (κ ^ 2) := by
    intro v hv
    have h : AnalyticAt ℝ (fun t : ℝ => helmholtzForm Ω (t ^ 2) v (u t)) κ :=
      analyticAt_helmholtzForm (analyticAt_id.pow _) analyticAt_const hu
    exact eq_at_of_eventuallyEq_punctured h.continuousAt continuousAt_const (hh.mono fun _ ht => ht.1 v hv)
  have htrace : u κ - F κ ∈ H10 Ω := (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    ((hu.continuousAt.sub hF.continuousAt).mono_left nhdsWithin_le_nhds) (hh.mono fun _ ht => ht.2.1)
  have hP := analyticAt_periodVector hΩ χ outer analyticAt_id hu κ
  have hz : periodVector χ outer κ κ (u κ) = 0 :=
    eq_at_of_eventuallyEq_punctured hP.continuousAt continuousAt_const (hh.mono fun _ ht => ht.2.2)
  let a := allComponentCoefficients outer 1 (c κ)
  have hFsub := periodBoundaryLift_sub_componentWaveLift_mem_H10 hΩ χ outer K 1 (c κ)
  have hB : u κ - componentWaveLiftH1 χ outer a K hΩ.2.2.1 ∈ H10 Ω := by
    change F κ - componentWaveLiftH1 χ outer a K hΩ.2.2.1 ∈ H10 Ω at hFsub
    have h := Submodule.add_mem (H10 Ω) htrace hFsub
    simpa only [sub_add_sub_cancel] using h
  refine ⟨⟨u κ, a, hB, hsol⟩, normalizedConjugate hΩ κ (u κ), allComponentCoefficients_outer _ _ _, ?_⟩
  apply firstOrderPair_normalizedConjugate hΩ χ outer hsol
  intro C hC
  have h := congrArg (fun x : PeriodSpace outer => x ⟨C, hC⟩) hz
  rw [periodVector_apply, PiLp.zero_apply] at h
  apply (mul_eq_zero.mp h).resolve_left
  rw [← Complex.ofReal_one, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (show (κ ^ 2 + 1 : ℝ) ≠ 0 by positivity)

set_option maxHeartbeats 3900000 in
theorem false_of_aligned_seed_index_one (hΩM : Ω ≤ M) (hM : IsAdmissible M)
    (hinside : exterior (outer : Set Point) ⊆ (M : Set Point))
    (hCb : ∀ C : exteriorComponents (Ω : Set Point), C ≠ outer → Bornology.IsBounded (C : Set Point))
    {κ : ℝ} (hκ : 0 < κ) (seed : ThresholdSeed hΩ χ outer (κ ^ 2)) (hseed : seed.K = seedFrequency κ)
    (hreg : dirichletEigenspace M (κ ^ 2) = ⊥) {u : H1 Ω} (hd : u ∈ dirichletEigenspace Ω (κ ^ 2)) (hu : u ≠ 0)
    (hindex : NegativeIndexAtMost (helmholtzForm Ω (κ ^ 2)) (helmholtzSolutions Ω (κ ^ 2)) 1) : False := by
  classical
  let hb := hM.2.2.1
  obtain ⟨U, hU, hD, hFamily⟩ := exists_dense_scaledZeroPeriodWave_center_eq_zero hΩ χ outer hΩM hb hinside hCb hκ seed hseed hindex
  let A : (lowFrequencies (κ ^ 2) : Set Point) → Point := fun x => angularFrequency x.val
  let V := A ⁻¹' U
  have hOpen : IsOpenMap A := (isOpenMap_smul₀ (α := Point) (show (2 * Real.pi : ℝ) ≠ 0 by positivity)).comp
    (lowFrequencies (κ ^ 2)).isOpen.isOpenMap_subtype_val
  have hV : Dense V := hD.preimage hOpen
  let K (x : V) := A x.val
  have he (x : V) : ∃ (w : BoundaryWave hΩ χ outer (κ ^ 2) (K x)) (g : H1 Ω),
      w.coefficient outer = 1 ∧ FirstOrderPair κ w.field g := by
    obtain ⟨hdet, hzero⟩ := hFamily (K x) x.property
    exact exists_boundaryWave_of_center_eq_zero hΩ χ outer hκ (K x) hdet hzero
  choose w g hw hg using he
  let S := seedComplement hΩ (s := κ ^ 2) seed.K
  have hS : NonnegativeOn (helmholtzForm Ω (κ ^ 2)) S := (threshold_seedCone hΩ χ outer (sq_nonneg κ) seed hindex).1
  apply false_of_dense_boundaryWaves hΩM hΩ hM χ outer hinside hCb hκ hreg hd hu hV w hw g hg S hS
  intro x
  refine ⟨combinedConjugate_mem_helmholtzSolutions (hg x) (K x), ?_⟩
  let c : exteriorComponents (Ω : Set Point) → ℂ := fun _ => 1
  let e := planeWaveH1 hΩ.2.2.1 (seedFrequency κ)
  let W := componentWaveOverlap χ outer hb c (w x).coefficient (seedFrequency κ) (K x)
  have h₀ : e - componentWaveLiftH1 χ outer c (seedFrequency κ) hΩ.2.2.1 ∈ H10 Ω := by
    rw [show componentWaveLiftH1 χ outer c (seedFrequency κ) hΩ.2.2.1 = e from componentWaveLiftH1_one χ outer _ _]
    rw [sub_self]
    exact Submodule.zero_mem _
  have hB (i : Fin 2) := boundaryCoordinateForm_componentWaveLift χ outer hb hΩ hΩM hinside hCb c (w x).coefficient
    (seedFrequency κ) (K x) i h₀ (w x).trace
  have hx := (hg x).combinedConjugate_orthogonal_seed hΩ.2.2.1 (K x) W
    (by simpa only [seedFrequency_apply_zero] using hB 0)
    (by simpa only [seedFrequency_apply_one, Complex.ofReal_zero, sub_zero] using hB 1)
  change helmholtzForm Ω (κ ^ 2) (planeWaveH1 hΩ.2.2.1 seed.K)
    (combinedConjugate κ (K x) (w x).field (g x)) = 0
  rw [hseed]
  exact hx

end PlanarEigenvalueComparison
