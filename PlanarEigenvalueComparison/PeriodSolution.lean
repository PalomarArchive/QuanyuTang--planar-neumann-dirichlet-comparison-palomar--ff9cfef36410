module

public import PlanarEigenvalueComparison.PeriodPositivity
public import PlanarEigenvalueComparison.AnalyticConjugates
import Mathlib.Tactic.FieldSimp

/-! # Solving the analytic period equations and passing to the threshold -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 6

open Filter Matrix Set TopologicalSpace
open scoped InnerProductSpace Matrix Topology Classical

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point} [Fintype (exteriorComponents (Ω : Set Point))]
variable (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point)) (outer : exteriorComponents (Ω : Set Point))

/-- Cramér's solution of the row-scaled equations. -/
def zeroPeriodCoefficients (κ t : ℝ) (K : Point) : innerComponents outer → ℂ := by
  classical
  exact periodCoefficients (scaledPeriodMatrix hΩ χ outer κ t K) (scaledOuterPeriod hΩ χ outer κ t K)

/-- The scaled solution with outer coefficient one. -/
def scaledZeroPeriodWave (κ t : ℝ) (K : Point) : H1 Ω :=
  elementaryScaledWave hΩ χ κ t K outer + ∑ j : innerComponents outer,
    zeroPeriodCoefficients hΩ χ outer κ t K j • elementaryScaledWave hΩ χ κ t K j.val

theorem analyticAt_zeroPeriodCoefficients_parameter {κ : ℝ} (hκ : 0 < κ) (K : Point)
    (hdet : (scaledPeriodMatrix hΩ χ outer κ κ K).det ≠ 0) (j : innerComponents outer) :
    AnalyticAt ℝ (fun t => zeroPeriodCoefficients hΩ χ outer κ t K j) κ := by
  classical
  apply analyticAt_periodCoefficients (analyticAt_scaledPeriodMatrix_parameter hΩ χ outer κ K hκ) _ hdet j
  intro i
  exact ((PiLp.proj 2 (fun _ : innerComponents outer => ℂ) i : PeriodSpace outer →L[ℝ] ℂ).analyticAt _).comp
    (analyticAt_scaledPeriodColumn_parameter hΩ χ outer κ K outer hκ)

theorem analyticAt_scaledZeroPeriodWave_parameter {κ : ℝ} (hκ : 0 < κ) (K : Point)
    (hdet : (scaledPeriodMatrix hΩ χ outer κ κ K).det ≠ 0) :
    AnalyticAt ℝ (fun t => scaledZeroPeriodWave hΩ χ outer κ t K) κ := by
  have he := analyticAt_elementaryScaledWave_parameter hΩ χ κ K
  apply (he outer).add
  apply analyticAt_finset_sum_apply
  intro j _
  exact (analyticAt_zeroPeriodCoefficients_parameter hΩ χ outer hκ K hdet j).smul (he j.val)

theorem scaledZeroPeriodWave_center_mem {κ : ℝ} (K : Point) :
    scaledZeroPeriodWave hΩ χ outer κ κ K ∈ dirichletEigenspace Ω (κ ^ 2) :=
  Submodule.add_mem _ (elementaryScaledWave_residue_mem hΩ χ κ K outer)
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (elementaryScaledWave_residue_mem hΩ χ κ K j.val))

theorem scaledZeroPeriodWave_eventually_solution (κ : ℝ) (K : Point) :
    ∀ᶠ t : ℝ in 𝓝 κ, scaledZeroPeriodWave hΩ χ outer κ t K ∈ helmholtzSolutions Ω (t ^ 2) := by
  have he := Filter.eventually_all.mpr (fun C => elementaryScaledWave_eventually_solution hΩ χ κ K C)
  exact he.mono fun t ht => Submodule.add_mem _ (ht outer)
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (ht j.val))

set_option maxHeartbeats 2300000 in
theorem scaledZeroPeriodWave_trace_basis (κ t : ℝ) (K : Point) :
    scaledZeroPeriodWave hΩ χ outer κ t K - ((t ^ 2 - κ ^ 2 : ℝ) : ℂ) •
      periodBoundaryLift hΩ χ outer K 1 (zeroPeriodCoefficients hΩ χ outer κ t K) ∈ H10 Ω := by
  let a := zeroPeriodCoefficients hΩ χ outer κ t K
  let δ : ℂ := ((t ^ 2 - κ ^ 2 : ℝ) : ℂ)
  let F := periodBoundaryLift hΩ χ outer K 1 a
  let u := scaledZeroPeriodWave hΩ χ outer κ t K
  have hSum : (∑ j : innerComponents outer, a j • (elementaryScaledWave hΩ χ κ t K j.val -
      δ • componentBasisWave hΩ χ j.val K)) ∈ H10 Ω :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (elementaryScaledWave_trace hΩ χ κ t K j.val)
  have hS := Submodule.add_mem (H10 Ω) (elementaryScaledWave_trace hΩ χ κ t K outer) hSum
  change u - δ • F ∈ H10 Ω
  have hcomm (j : innerComponents outer) :
      a j • (δ • componentBasisWave hΩ χ j.val K) = δ • (a j • componentBasisWave hΩ χ j.val K) :=
    smul_comm (a j) δ _
  simp only [smul_sub, hcomm, Finset.sum_sub_distrib, ← Finset.smul_sum] at hS
  dsimp [u, F, scaledZeroPeriodWave, periodBoundaryLift]
  rw [one_smul, smul_add, add_sub_add_comm]
  exact hS

theorem scaledZeroPeriodWave_trace (κ t : ℝ) (K : Point) :
    scaledZeroPeriodWave hΩ χ outer κ t K - ((t ^ 2 - κ ^ 2 : ℝ) : ℂ) •
      componentWaveLiftH1 χ outer (allComponentCoefficients outer 1 (zeroPeriodCoefficients hΩ χ outer κ t K))
        K hΩ.2.2.1 ∈ H10 Ω := by
  let a := zeroPeriodCoefficients hΩ χ outer κ t K
  let δ : ℂ := ((t ^ 2 - κ ^ 2 : ℝ) : ℂ)
  have hFL := periodBoundaryLift_sub_componentWaveLift_mem_H10 hΩ χ outer K 1 a
  have hu := scaledZeroPeriodWave_trace_basis hΩ χ outer κ t K
  change scaledZeroPeriodWave hΩ χ outer κ t K - δ • periodBoundaryLift hΩ χ outer K 1 a ∈ H10 Ω at hu
  change scaledZeroPeriodWave hΩ χ outer κ t K -
    δ • componentWaveLiftH1 χ outer (allComponentCoefficients outer 1 a) K hΩ.2.2.1 ∈ H10 Ω
  have h := Submodule.add_mem (H10 Ω) hu (Submodule.smul_mem _ δ hFL)
  simpa only [smul_sub, sub_add_sub_cancel] using h

set_option maxHeartbeats 2400000 in
theorem scaledZeroPeriodWave_periods_off_center {κ t : ℝ} (K : Point)
    (ht : t ≠ κ) (ht' : t ^ 2 ≠ κ ^ 2) (hdet : (scaledPeriodMatrix hΩ χ outer κ t K).det ≠ 0) :
    periodVector χ outer κ t (scaledZeroPeriodWave hΩ χ outer κ t K) = 0 := by
  classical
  let B := dirichletPeriodMap χ outer κ
  let δ : ℂ := ((t ^ 2 - κ ^ 2 : ℝ) : ℂ)
  have hδ : δ ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht')
  let a := zeroPeriodCoefficients hΩ χ outer κ t K
  let P := periodRowScaling B δ
  let L := periodVector χ outer κ t
  have hrow : scaledPeriodColumn hΩ χ outer κ t K outer +
      ∑ j : innerComponents outer, a j • scaledPeriodColumn hΩ χ outer κ t K j.val = 0 := by
    have hEq := periodCoefficients_eq_zero (scaledPeriodMatrix hΩ χ outer κ t K) (scaledOuterPeriod hΩ χ outer κ t K) hdet
    apply PiLp.ext
    intro j
    have h := congrFun hEq j
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, scaledOuterPeriod, scaledPeriodMatrix,
      Matrix.of_apply] at h
    simp only [PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      PiLp.zero_apply, smul_eq_mul]
    simpa only [a, zeroPeriodCoefficients, scaledPeriodMatrix, mul_comm, add_comm] using h
  let T := (δ⁻¹ • P).comp L
  have hT (v : H1 Ω) : T v = P (δ⁻¹ • L v) := by
    change δ⁻¹ • P (L v) = _
    rw [map_smul]
  have hTcol (C : exteriorComponents (Ω : Set Point)) :
      T (elementaryScaledWave hΩ χ κ t K C) = scaledPeriodColumn hΩ χ outer κ t K C := by
    rw [hT]
    exact (scaledPeriodColumn_ne hΩ χ outer K C ht ht').symm
  have he : P (δ⁻¹ • L (scaledZeroPeriodWave hΩ χ outer κ t K)) = 0 := by
    rw [← hT]
    simpa only [scaledZeroPeriodWave, map_add, map_sum, map_smul, hTcol] using hrow
  have hk := (periodRowScaling_eq_zero_iff B hδ _).mp he
  exact (smul_eq_zero.mp hk).resolve_left (inv_ne_zero hδ)

theorem scaledZeroPeriodWave_eventually_periods {κ : ℝ} (hκ : 0 < κ) (K : Point)
    (hdet : (scaledPeriodMatrix hΩ χ outer κ κ K).det ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 κ, periodVector χ outer κ t (scaledZeroPeriodWave hΩ χ outer κ t K) = 0 := by
  classical
  let u (t : ℝ) := scaledZeroPeriodWave hΩ χ outer κ t K
  let f (t : ℝ) := periodVector χ outer κ t (u t)
  have hf : AnalyticAt ℝ f κ := analyticAt_periodVector hΩ χ outer analyticAt_id
    (analyticAt_scaledZeroPeriodWave_parameter hΩ χ outer hκ K hdet) κ
  have hA := analyticAt_matrix_det (analyticAt_scaledPeriodMatrix_parameter hΩ χ outer κ K hκ)
  have hdetNear : ∀ᶠ t : ℝ in 𝓝 κ, (scaledPeriodMatrix hΩ χ outer κ t K).det ≠ 0 :=
    hA.continuousAt ((isOpen_ne.mem_nhds hdet) : {z : ℂ | z ≠ 0} ∈ 𝓝 _)
  have hpos : ∀ᶠ t : ℝ in 𝓝 κ, 0 < t := isOpen_Ioi.mem_nhds hκ
  have hpunc : f =ᶠ[𝓝[≠] κ] 0 := by
    filter_upwards [hdetNear.filter_mono nhdsWithin_le_nhds, eventually_sq_ne_of_pos hκ,
      self_mem_nhdsWithin (s := {κ}ᶜ)] with t ht ht' htκ
    exact scaledZeroPeriodWave_periods_off_center hΩ χ outer K htκ ht' ht
  have hfκ := eq_at_of_eventuallyEq_punctured hf.continuousAt (continuousAt_const (y := (0 : PeriodSpace outer))) hpunc
  filter_upwards [hdetNear, hpos] with t ht htp
  by_cases htκ : t = κ
  · subst t
    exact hfκ
  · exact scaledZeroPeriodWave_periods_off_center hΩ χ outer K htκ
      (fun h => htκ ((sq_eq_sq₀ htp.le hκ.le).mp h)) ht

theorem scaledZeroPeriodWave_eventually_firstOrder {κ : ℝ} (hκ : 0 < κ) (K : Point)
    (hdet : (scaledPeriodMatrix hΩ χ outer κ κ K).det ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 κ, FirstOrderPair t (scaledZeroPeriodWave hΩ χ outer κ t K)
      (normalizedConjugate hΩ t (scaledZeroPeriodWave hΩ χ outer κ t K)) := by
  filter_upwards [scaledZeroPeriodWave_eventually_solution hΩ χ outer κ K,
    scaledZeroPeriodWave_eventually_periods hΩ χ outer hκ K hdet] with t ht hzero
  apply firstOrderPair_normalizedConjugate hΩ χ outer ht
  intro C hC
  have h := congrArg (fun a : PeriodSpace outer => a ⟨C, hC⟩) hzero
  rw [periodVector_apply, PiLp.zero_apply] at h
  apply (mul_eq_zero.mp h).resolve_left
  rw [← Complex.ofReal_one, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (show (κ ^ 2 + 1 : ℝ) ≠ 0 by positivity)

end PlanarEigenvalueComparison
