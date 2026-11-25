module

public import PlanarEigenvalueComparison.SmoothConvolution
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! # Identification of smooth convolution with the `L²` average of translates -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace

namespace PlanarEigenvalueComparison

private theorem exists_norm_bound_of_compactSupport {f : Point → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

set_option maxHeartbeats 1650000 in
private theorem integral_smul_smoothConvolution {ρ φ : Point → ℝ} {u : L2 WholePlane}
    (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hu : Integrable (u : Point → ℂ)) :
    (∫ x, φ x • smoothConvolution ρ u x) = ∫ a, ρ a • ∫ x, φ x • u (x - a) := by
  let F (x y : Point) : ℂ := φ x • (ρ (x - y) • u y)
  let G (y a : Point) : ℂ := φ (a + y) • (ρ a • u y)
  obtain ⟨R, hR, hρbound⟩ := exists_norm_bound_of_compactSupport hρ hρc
  obtain ⟨C, hC, hφbound⟩ := exists_norm_bound_of_compactSupport hφ hφc
  have hφI : Integrable φ (volume : Measure Point) := hφ.integrable_of_hasCompactSupport hφc
  have hρI : Integrable ρ (volume : Measure Point) := hρ.integrable_of_hasCompactSupport hρc
  have hF : Integrable (Function.uncurry F) ((volume : Measure Point).prod volume) := by
    apply ((hφI.norm.mul_const R).mul_prod hu.norm).mono'
    · exact (hφ.comp continuous_fst).aestronglyMeasurable.smul
        ((hρ.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.smul
          ((Lp.stronglyMeasurable u).comp_measurable measurable_snd).aestronglyMeasurable)
    · exact Eventually.of_forall fun p => by
        change ‖φ p.1 • (ρ (p.1 - p.2) • u p.2)‖ ≤ ‖φ p.1‖ * R * ‖u p.2‖
        rw [norm_smul, norm_smul, mul_assoc]
        gcongr
        exact hρbound _
  have hG : Integrable (Function.uncurry G) ((volume : Measure Point).prod volume) := by
    apply ((hu.norm.const_mul C).mul_prod hρI.norm).mono'
    · exact (hφ.comp (continuous_snd.add continuous_fst)).aestronglyMeasurable.smul
        ((hρ.comp continuous_snd).aestronglyMeasurable.smul
          ((Lp.stronglyMeasurable u).comp_measurable measurable_fst).aestronglyMeasurable)
    · exact Eventually.of_forall fun p => by
        change ‖φ (p.2 + p.1) • (ρ p.2 • u p.1)‖ ≤ C * ‖u p.1‖ * ‖ρ p.2‖
        rw [norm_smul, norm_smul, mul_right_comm C, mul_assoc C]
        exact mul_le_mul_of_nonneg_right (hφbound _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    _ = ∫ x, ∫ y, F x y := by simp_rw [smoothConvolution, ← integral_smul, F]
    _ = ∫ y, ∫ x, F x y := integral_integral_swap hF
    _ = ∫ y, ∫ a, G y a := by
      apply integral_congr_ae
      filter_upwards with y
      simpa [F, G] using (integral_add_right_eq_self (μ := volume) (f := fun x => F x y) y).symm
    _ = ∫ a, ∫ y, G y a := integral_integral_swap hG
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with a
      rw [← integral_smul]
      rw [← integral_add_right_eq_self (μ := volume) (f := fun x => ρ a • (φ x • u (x - a))) a]
      apply integral_congr_ae
      filter_upwards with y
      simp [G, add_comm a y, mul_left_comm]

set_option maxHeartbeats 1550000 in
/-- The smooth convolution represents the average of translates whenever
the input is integrable and the convolution is square-integrable. -/
theorem averageGlobalL2_eq_convolution_toLp {ρ : Point → ℝ} (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    {u : L2 WholePlane} (hu : Integrable (u : Point → ℂ))
    (hc : MemLp (smoothConvolution ρ u) 2 wholePlaneMeasure) :
    averageGlobalL2 ρ u = hc.toLp (smoothConvolution ρ u) := by
  apply eq_of_inner_realTestValue
  intro φ
  let L : L2 WholePlane →L[ℝ] ℂ := (innerSL ℂ (realTestValue φ)).restrictScalars ℝ
  have hI := integrable_translateGlobalL2_smul hρ hρc u
  change L (∫ a, ρ a • translateGlobalL2 a u) = ⟪realTestValue φ, hc.toLp (smoothConvolution ρ u)⟫_ℂ
  rw [← L.integral_comp_comm hI, inner_realTestValue]
  have htest (a : Point) : L (ρ a • translateGlobalL2 a u) = ρ a • ∫ x, φ x • u (x - a) := by
    rw [map_smul]
    apply congrArg (fun z : ℂ => ρ a • z)
    change ⟪realTestValue φ, translateGlobalL2 a u⟫_ℂ = _
    rw [inner_realTestValue]
    calc
      _ = ∫ x, φ x • u (x - a) ∂wholePlaneMeasure :=
        integral_congr_ae ((translateGlobalL2_ae a u).mono fun x hx => congrArg (fun z : ℂ => φ x • z) hx)
      _ = _ := integral_wholePlane _
  simp_rw [htest]
  calc
    _ = ∫ x, φ x • smoothConvolution ρ u x :=
      (integral_smul_smoothConvolution hρ hρc φ.continuous φ.hasCompactSupport hu).symm
    _ = ∫ x, φ x • smoothConvolution ρ u x ∂wholePlaneMeasure := (integral_wholePlane _).symm
    _ = _ := integral_congr_ae (hc.coeFn_toLp.mono fun x hx => congrArg (fun z : ℂ => φ x • z) hx.symm)

end PlanarEigenvalueComparison
