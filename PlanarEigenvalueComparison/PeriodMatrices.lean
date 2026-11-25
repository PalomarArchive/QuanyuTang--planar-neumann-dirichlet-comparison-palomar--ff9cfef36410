module

public import PlanarEigenvalueComparison.PeriodLifts
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Removing the common Dirichlet pole from the period equations -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 6

open Filter Set TopologicalSpace
open scoped InnerProductSpace Matrix Topology Classical

namespace PlanarEigenvalueComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The divided difference in energy when the family is parametrized by wave number. -/
def squareParameterSlope (f : ℝ → E) (κ t : ℝ) : E := (t + κ)⁻¹ • dslope f κ t

theorem squareParameterSlope_ne (f : ℝ → E) {κ t : ℝ} (h : t ≠ κ) :
    squareParameterSlope f κ t = (t ^ 2 - κ ^ 2)⁻¹ • (f t - f κ) := by
  rw [squareParameterSlope, dslope_of_ne _ h, slope_def_module, smul_smul, ← mul_inv, show (t + κ) * (t - κ) = t ^ 2 - κ ^ 2 by ring]

theorem analyticAt_squareParameterSlope {f : ℝ → E} {κ : ℝ} (hκ : 0 < κ) (hf : AnalyticAt ℝ f κ) :
    AnalyticAt ℝ (squareParameterSlope f κ) κ := by
  let d (t : ℝ) := t + κ
  have hd : AnalyticAt ℝ d κ := analyticAt_id.add analyticAt_const
  have hd₀ : d κ ≠ 0 := by dsimp [d]; positivity
  exact (hd.inv hd₀).smul (analyticAt_dslope_real hf)

theorem squareParameterSlope_same (f : ℝ → E) (κ : ℝ) : squareParameterSlope f κ κ = (κ + κ)⁻¹ • deriv f κ := by
  rw [squareParameterSlope, dslope_same]

set_option maxHeartbeats 1600000 in
theorem analyticAt_squareParameterSlope_center [CompleteSpace E] {f : ℝ × Point → E} {κ : ℝ} {K : Point}
    (hf : AnalyticAt ℝ f (κ, K)) :
    AnalyticAt ℝ (fun L : Point => squareParameterSlope (fun t => f (t, L)) κ κ) K := by
  let p (L : Point) : ℝ × Point := (κ, L)
  have hC : AnalyticAt ℝ p K := analyticAt_const.prod analyticAt_id
  let ev := ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : Point))
  let d := fderiv ℝ f ∘ p
  have hder : AnalyticAt ℝ (fderiv ℝ f) (p K) := hf.fderiv
  have hcomp : AnalyticAt ℝ d K := hder.comp hC
  have ha : AnalyticAt ℝ (ev ∘ d) K :=
    AnalyticAt.comp (g := ev) (f := d) (x := K) (ev.analyticAt (d K)) hcomp
  have he : (ev ∘ d) =ᶠ[𝓝 K] (fun L => deriv (fun t => f (t, L)) κ) := by
    have hh : ∀ᶠ L : Point in 𝓝 K, AnalyticAt ℝ f (κ, L) := hC.continuousAt hf.eventually_analyticAt
    filter_upwards [hh] with L hL
    have hφ : HasDerivAt (fun t : ℝ => (t, L)) ((1 : ℝ), (0 : Point)) κ :=
      (hasDerivAt_id κ).prodMk (hasDerivAt_const κ L)
    exact (hL.differentiableAt.hasFDerivAt.comp_hasDerivAt κ hφ).deriv.symm
  simp only [squareParameterSlope_same]
  exact (ha.congr he).const_smul (c := (κ + κ)⁻¹)

variable {Ω : Opens Point} [Fintype (exteriorComponents (Ω : Set Point))]
variable (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point)) (outer : exteriorComponents (Ω : Set Point))

/-- Pole-free part of an elementary column before projection off the image of the residue. -/
def elementaryRegularPeriod (κ t : ℝ) (K : Point) (C : exteriorComponents (Ω : Set Point)) : PeriodSpace outer :=
  squareParameterSlope (fun r => elementaryPeriod hΩ χ outer κ r K C) κ t

/-- The row-scaled period column, defined at the resonant value of the parameter. -/
def scaledPeriodColumn (κ t : ℝ) (K : Point) (C : exteriorComponents (Ω : Set Point)) : PeriodSpace outer :=
  let B := dirichletPeriodMap χ outer κ
  B.range.starProjection (elementaryPeriod hΩ χ outer κ t K C) +
    B.rangeᗮ.starProjection (elementaryRegularPeriod hΩ χ outer κ t K C)

theorem scaledPeriodColumn_ne (K : Point) (C : exteriorComponents (Ω : Set Point)) {κ t : ℝ}
    (ht : t ≠ κ) (hd : t ^ 2 ≠ κ ^ 2) :
    scaledPeriodColumn hΩ χ outer κ t K C = periodRowScaling (dirichletPeriodMap χ outer κ) ((t ^ 2 - κ ^ 2 : ℝ) : ℂ)
      ((((t ^ 2 - κ ^ 2 : ℝ) : ℂ)⁻¹) • elementaryPeriod hΩ χ outer κ t K C) := by
  let B := dirichletPeriodMap χ outer κ
  let f (r : ℝ) := elementaryPeriod hΩ χ outer κ r K C
  let P := B.range.starProjection
  let Q := B.rangeᗮ.starProjection
  let δ : ℂ := (t ^ 2 - κ ^ 2 : ℝ)
  have hn : δ ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hd)
  have hQ : Q (f κ) = 0 := B.rangeᗮ.starProjection_apply_eq_zero_iff.mpr
    (B.range.le_orthogonal_orthogonal (elementaryPeriod_at_resonance_mem_range hΩ χ outer κ K C))
  change P (f t) + Q (squareParameterSlope f κ t) = δ • P (δ⁻¹ • f t) + Q (δ⁻¹ • f t)
  rw [squareParameterSlope_ne f ht, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hd' : (((t ^ 2 - κ ^ 2)⁻¹ : ℝ) : ℂ) = δ⁻¹ := Complex.ofReal_inv _
  simp only [map_smul, map_sub, hQ, sub_zero, smul_smul, mul_inv_cancel₀ hn, one_smul]
  exact congrArg (fun z : ℂ => P (f t) + z • Q (f t)) hd'

set_option maxHeartbeats 1700000 in
theorem analyticAt_scaledPeriodColumn_parameter (κ : ℝ) (K : Point)
    (C : exteriorComponents (Ω : Set Point)) (hκ : 0 < κ) :
    AnalyticAt ℝ (fun t => scaledPeriodColumn hΩ χ outer κ t K C) κ := by
  let B := dirichletPeriodMap χ outer κ
  let P := B.range.starProjection.restrictScalars ℝ
  let Q := B.rangeᗮ.starProjection.restrictScalars ℝ
  let a (t : ℝ) : ℝ × Point := (t, K)
  let F (p : ℝ × Point) := elementaryPeriod hΩ χ outer κ p.1 p.2 C
  let f := F ∘ a
  let g := squareParameterSlope f κ
  have ha : AnalyticAt ℝ a κ := analyticAt_id.prod analyticAt_const
  have hF : AnalyticAt ℝ F (a κ) := analyticAt_elementaryPeriod hΩ χ outer κ K C
  have hf : AnalyticAt ℝ f κ := hF.comp ha
  have hg : AnalyticAt ℝ g κ := analyticAt_squareParameterSlope hκ hf
  have hP : AnalyticAt ℝ (P ∘ f) κ := (P.analyticAt (f κ)).comp hf
  have hQ : AnalyticAt ℝ (Q ∘ g) κ := (Q.analyticAt (g κ)).comp hg
  change AnalyticAt ℝ ((P ∘ f) + (Q ∘ g)) κ
  exact hP.add hQ

set_option maxHeartbeats 1800000 in
theorem analyticAt_scaledPeriodColumn_center (κ : ℝ) (K : Point)
    (C : exteriorComponents (Ω : Set Point)) :
    AnalyticAt ℝ (fun L => scaledPeriodColumn hΩ χ outer κ κ L C) K := by
  let B := dirichletPeriodMap χ outer κ
  let P := B.range.starProjection.restrictScalars ℝ
  let Q := B.rangeᗮ.starProjection.restrictScalars ℝ
  let a (L : Point) : ℝ × Point := (κ, L)
  let F (p : ℝ × Point) := elementaryPeriod hΩ χ outer κ p.1 p.2 C
  let f := F ∘ a
  let g (L : Point) := squareParameterSlope (fun t => F (t, L)) κ κ
  have ha : AnalyticAt ℝ a K := analyticAt_const.prod analyticAt_id
  have hF : AnalyticAt ℝ F (a K) := analyticAt_elementaryPeriod hΩ χ outer κ K C
  have hf : AnalyticAt ℝ f K := hF.comp ha
  have hg : AnalyticAt ℝ g K := analyticAt_squareParameterSlope_center (f := F) hF
  have hP : AnalyticAt ℝ (P ∘ f) K := (P.analyticAt (f K)).comp hf
  have hQ : AnalyticAt ℝ (Q ∘ g) K := (Q.analyticAt (g K)).comp hg
  change AnalyticAt ℝ ((P ∘ f) + (Q ∘ g)) K
  exact hP.add hQ

/-- The columns for the bounded components in the row-scaled system. -/
def scaledPeriodMatrix (κ t : ℝ) (K : Point) : Matrix (innerComponents outer) (innerComponents outer) ℂ :=
  Matrix.of fun i j => scaledPeriodColumn hΩ χ outer κ t K j.val i

/-- The known outer component column in the row-scaled system. -/
def scaledOuterPeriod (κ t : ℝ) (K : Point) : innerComponents outer → ℂ :=
  fun i => scaledPeriodColumn hΩ χ outer κ t K outer i

theorem analyticAt_scaledPeriodMatrix_parameter (κ : ℝ) (K : Point) (hκ : 0 < κ) (i j : innerComponents outer) :
    AnalyticAt ℝ (fun t => scaledPeriodMatrix hΩ χ outer κ t K i j) κ :=
  ((PiLp.proj 2 (fun _ : innerComponents outer => ℂ) i : PeriodSpace outer →L[ℝ] ℂ).analyticAt _).comp
    (analyticAt_scaledPeriodColumn_parameter hΩ χ outer κ K j.val hκ)

theorem analyticAt_scaledPeriodMatrix_center (κ : ℝ) (K : Point) (i j : innerComponents outer) :
    AnalyticAt ℝ (fun L => scaledPeriodMatrix hΩ χ outer κ κ L i j) K :=
  ((PiLp.proj 2 (fun _ : innerComponents outer => ℂ) i : PeriodSpace outer →L[ℝ] ℂ).analyticAt _).comp
    (analyticAt_scaledPeriodColumn_center hΩ χ outer κ K j.val)

end PlanarEigenvalueComparison
