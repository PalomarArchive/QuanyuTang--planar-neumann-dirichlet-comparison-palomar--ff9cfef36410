module

public import PlanarEigenvalueComparison.ComponentPeriodTrace
public import PlanarEigenvalueComparison.ThresholdCone
import Mathlib.Tactic.Linarith

/-! # Compatible inner boundary data and the period residue adjoint -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 6

open Filter Matrix Set TopologicalSpace
open scoped InnerProductSpace Matrix Topology Classical

namespace PlanarEigenvalueComparison

theorem analyticAt_finset_sum_apply {X E ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset ι} {f : ι → X → E} {x : X}
    (h : ∀ i ∈ s, AnalyticAt ℝ (f i) x) : AnalyticAt ℝ (fun y => ∑ i ∈ s, f i y) x := by
  have he : (∑ i ∈ s, f i) = fun y => ∑ i ∈ s, f i y := by funext y; rw [Finset.sum_apply]
  exact he ▸ Finset.analyticAt_sum s h

theorem eventually_sq_ne_of_pos {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ t : ℝ in 𝓝[≠] κ, t ^ 2 ≠ κ ^ 2 := by
  have hpos : ∀ᶠ t : ℝ in 𝓝 κ, t ∈ Ioi (0 : ℝ) :=
    isOpen_Ioi.mem_nhds (show κ ∈ Ioi (0 : ℝ) from hκ)
  have ht : ∀ᶠ t : ℝ in 𝓝[≠] κ, 0 < t := hpos.filter_mono nhdsWithin_le_nhds
  filter_upwards [ht, (self_mem_nhdsWithin : {κ}ᶜ ∈ 𝓝[≠] κ)] with t ht' htκ
  exact fun he => htκ (mem_singleton_iff.mpr ((sq_eq_sq₀ ht'.le hκ.le).mp he))

theorem eq_at_of_eventuallyEq_punctured {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℝ → E} {κ : ℝ} (hf : ContinuousAt f κ) (hg : ContinuousAt g κ)
    (he : f =ᶠ[𝓝[≠] κ] g) : f κ = g κ :=
  tendsto_nhds_unique_of_eventuallyEq (hf.mono_left nhdsWithin_le_nhds) (hg.mono_left nhdsWithin_le_nhds) he

variable {Ω : Opens Point} [Fintype (exteriorComponents (Ω : Set Point))]
variable (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point)) (outer : exteriorComponents (Ω : Set Point))

/-- The residue of a scaled inner boundary lift as a map into the Dirichlet eigenspace. -/
def innerDirichletResidue (κ : ℝ) (K : Point) : PeriodSpace outer →L[ℂ] dirichletEigenspace Ω (κ ^ 2) :=
  ∑ C : innerComponents outer, (PiLp.proj 2 (fun _ : innerComponents outer => ℂ) C).smulRight
    ⟨elementaryScaledWave hΩ χ κ κ K C.val, elementaryScaledWave_residue_mem hΩ χ κ K C.val⟩

theorem innerDirichletResidue_apply (κ : ℝ) (K : Point) (a : PeriodSpace outer) :
    ((innerDirichletResidue hΩ χ outer κ K a : dirichletEigenspace Ω (κ ^ 2)) : H1 Ω) =
      ∑ C : innerComponents outer, a C • elementaryScaledWave hΩ χ κ κ K C.val := by
  simp [innerDirichletResidue]

set_option maxHeartbeats 2700000 in
theorem innerDirichletResidue_seed_eq_adjoint (κ : ℝ) :
    innerDirichletResidue hΩ χ outer κ (seedFrequency κ) = (dirichletPeriodMap χ outer κ).adjoint := by
  let C := innerDirichletResidue hΩ χ outer κ (seedFrequency κ)
  let B := dirichletPeriodMap χ outer κ
  let q := helmholtzForm Ω (κ ^ 2)
  let F (j : innerComponents outer) := componentBasisWave hΩ χ j.val (seedFrequency κ)
  let e (j : innerComponents outer) := elementaryScaledWave hΩ χ κ κ (seedFrequency κ) j.val
  let c : ℂ := ((κ ^ 2 : ℝ) : ℂ) + 1
  ext a : 1
  apply ext_inner_left ℂ
  intro d
  have hp (j : innerComponents outer) : mass Ω d.val (e j) = q d.val (F j) :=
    mass_scaledDirichletLift_residue (sq_nonneg κ) d.property (F j)
  have hb (j : innerComponents outer) : B d j = c * q (F j) d.val := by
    change periodVector χ outer κ κ d.val j = _
    rw [periodVector_apply, wavePeriod_eq_basisForm hΩ χ,
      boundaryCoordinateForm_of_right_mem_H10 0 d.property.1, mul_zero, add_zero]
  rw [B.adjoint_inner_right]
  calc
    ⟪d, C a⟫_ℂ = c * ∑ j, a j * q d.val (F j) := by
      rw [inner_of_dirichletEigenspace, innerDirichletResidue_apply]
      simp only [map_sum, map_smul, smul_eq_mul]
      change c * (∑ j, a j * mass Ω d.val (e j)) = c * ∑ j, a j * q d.val (F j)
      simp only [hp]
    _ = ⟪B d, a⟫_ℂ := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [RCLike.inner_apply]
      change c * (a j * q d.val (F j)) = a j * (starRingEnd ℂ) (B d j)
      rw [hb, map_mul, show (starRingEnd ℂ) c = c by simp [c],
        show (starRingEnd ℂ) (q (F j) d.val) = q d.val (F j) from
          (helmholtzForm_isSymm Ω (κ ^ 2)).eq (F j) d.val]
      ring

def scaledInnerWave (κ t : ℝ) (K : Point) (a : PeriodSpace outer) : H1 Ω :=
  ∑ j : innerComponents outer, a j • elementaryScaledWave hΩ χ κ t K j.val

def regularInnerWave (κ t : ℝ) (K : Point) (a : PeriodSpace outer) : H1 Ω :=
  squareParameterSlope (fun r => scaledInnerWave hΩ χ outer κ r K a) κ t

theorem analyticAt_elementaryScaledWave_parameter (κ : ℝ) (K : Point) (C : exteriorComponents (Ω : Set Point)) :
    AnalyticAt ℝ (fun t => elementaryScaledWave hΩ χ κ t K C) κ := by
  let p (t : ℝ) : ℝ × Point := (t, K)
  let F (z : ℝ × Point) := elementaryScaledWave hΩ χ κ z.1 z.2 C
  have hp : AnalyticAt ℝ p κ := analyticAt_id.prod analyticAt_const
  have hF : AnalyticAt ℝ F (p κ) := analyticAt_elementaryScaledWave hΩ χ κ K C
  change AnalyticAt ℝ (F ∘ p) κ
  exact hF.comp hp

theorem analyticAt_scaledInnerWave_parameter (κ : ℝ) (K : Point) (a : PeriodSpace outer) :
    AnalyticAt ℝ (fun t => scaledInnerWave hΩ χ outer κ t K a) κ := by
  unfold scaledInnerWave
  apply analyticAt_finset_sum_apply
  intro j _
  exact (analyticAt_elementaryScaledWave_parameter hΩ χ κ K j.val).const_smul (c := a j)

theorem analyticAt_regularInnerWave_parameter {κ : ℝ} (hκ : 0 < κ) (K : Point) (a : PeriodSpace outer) :
    AnalyticAt ℝ (fun t => regularInnerWave hΩ χ outer κ t K a) κ :=
  analyticAt_squareParameterSlope hκ (analyticAt_scaledInnerWave_parameter hΩ χ outer κ K a)

set_option maxHeartbeats 2750000 in
theorem regularInnerWave_eventually_solution_trace {κ : ℝ} (hκ : 0 < κ) (K : Point) (a : PeriodSpace outer)
    (hzero : innerDirichletResidue hΩ χ outer κ K a = 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] κ, regularInnerWave hΩ χ outer κ t K a ∈ helmholtzSolutions Ω (t ^ 2) ∧
      regularInnerWave hΩ χ outer κ t K a - periodBoundaryLift hΩ χ outer K 0 (fun j => a j) ∈ H10 Ω := by
  classical
  let v (t : ℝ) := scaledInnerWave hΩ χ outer κ t K a
  have h₀ : v κ = 0 := by
    have he := congrArg (fun x : dirichletEigenspace Ω (κ ^ 2) => (x : H1 Ω)) hzero
    change (∑ j : innerComponents outer, a j • elementaryScaledWave hΩ χ κ κ K j.val) = 0
    simpa only [innerDirichletResidue_apply, Submodule.coe_zero] using he
  have he : ∀ᶠ t : ℝ in 𝓝 κ, ∀ j : innerComponents outer,
      elementaryScaledWave hΩ χ κ t K j.val ∈ helmholtzSolutions Ω (t ^ 2) :=
    Filter.eventually_all.mpr fun j => elementaryScaledWave_eventually_solution hΩ χ κ K j.val
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin (s := {κ}ᶜ), eventually_sq_ne_of_pos hκ] with t ht ht' ht₀
  let δ : ℂ := ((t ^ 2 - κ ^ 2 : ℝ) : ℂ)
  have hδ : δ ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht₀)
  have hR : regularInnerWave hΩ χ outer κ t K a = δ⁻¹ • v t := by
    change squareParameterSlope v κ t = _
    rw [squareParameterSlope_ne v (show t ≠ κ from ht'), h₀, sub_zero, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact congrArg (fun z : ℂ => z • v t) (Complex.ofReal_inv _)
  rw [hR]
  constructor
  · exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (ht j))
  · have hv : v t - δ • periodBoundaryLift hΩ χ outer K 0 (fun j => a j) ∈ H10 Ω := by
      have hs : (∑ j : innerComponents outer, a j • (elementaryScaledWave hΩ χ κ t K j.val -
          δ • componentBasisWave hΩ χ j.val K)) ∈ H10 Ω :=
        Submodule.sum_mem (H10 Ω) fun j _ => Submodule.smul_mem _ (a j)
          (elementaryScaledWave_trace hΩ χ κ t K j.val)
      have hcomm (j : innerComponents outer) :
          a j • (δ • componentBasisWave hΩ χ j.val K) = δ • (a j • componentBasisWave hΩ χ j.val K) :=
        smul_comm (a j) δ _
      simp only [smul_sub, Finset.sum_sub_distrib, hcomm, ← Finset.smul_sum] at hs
      simpa [v, scaledInnerWave, periodBoundaryLift, δ] using hs
    have hz := Submodule.smul_mem (H10 Ω) δ⁻¹ hv
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ hδ, one_smul] at hz

theorem regularInnerWave_center_solution_trace {κ : ℝ} (hκ : 0 < κ) (K : Point) (a : PeriodSpace outer)
    (hzero : innerDirichletResidue hΩ χ outer κ K a = 0) :
    regularInnerWave hΩ χ outer κ κ K a ∈ helmholtzSolutions Ω (κ ^ 2) ∧
      regularInnerWave hΩ χ outer κ κ K a - periodBoundaryLift hΩ χ outer K 0 (fun j => a j) ∈ H10 Ω := by
  let u (t : ℝ) := regularInnerWave hΩ χ outer κ t K a
  have hu : AnalyticAt ℝ u κ := analyticAt_regularInnerWave_parameter hΩ χ outer hκ K a
  have ho := regularInnerWave_eventually_solution_trace hΩ χ outer hκ K a hzero
  constructor
  · intro v hv
    have he : AnalyticAt ℝ (fun t => helmholtzForm Ω (t ^ 2) v (u t)) κ :=
      analyticAt_helmholtzForm (analyticAt_id.pow _) analyticAt_const hu
    exact eq_at_of_eventuallyEq_punctured he.continuousAt continuousAt_const (ho.mono fun _ ht => ht.1 _ hv)
  · exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
      ((hu.continuousAt.sub continuousAt_const).mono_left nhdsWithin_le_nhds) (ho.mono fun _ ht => ht.2)

end PlanarEigenvalueComparison
