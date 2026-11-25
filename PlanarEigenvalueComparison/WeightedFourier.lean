module

public import PlanarEigenvalueComparison.FourierEnergy
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted Fourier restriction to the low-frequency ball -/

public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

theorem continuous_frequencyWeight (s : ℝ) : Continuous (frequencyWeight s) :=
  Real.continuous_sqrt.comp (continuous_const.sub continuous_frequencyEnergy)

private theorem abs_frequencyWeight_le {s : ℝ} {η : Point} :
    |frequencyWeight s η| ≤ Real.sqrt (max s 0) := by
  rw [frequencyWeight, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((sub_le_self _ (sq_nonneg _)).trans (le_max_left _ _))

private def weightedFourierFun (s : ℝ) (u : L2 Ω) (η : Point) : ℂ :=
  (frequencyWeight s η : ℂ) * fourierOfDomain u η

private theorem memLp_weightedFourierFun (hb : Bornology.IsBounded (Ω : Set Point)) (s : ℝ) (u : L2 Ω) :
    MemLp (weightedFourierFun s u) 2 (volume.restrict (lowFrequencies s : Set Point)) := by
  have h := (fourierOfDomain_memLp hb u).restrict (s := (lowFrequencies s : Set Point))
  have hc : Continuous (weightedFourierFun s u) :=
    (Complex.continuous_ofReal.comp (continuous_frequencyWeight s)).mul (continuous_fourierOfDomain hb u)
  apply h.of_le_mul (c := Real.sqrt (max s 0)) hc.aestronglyMeasurable
  filter_upwards with η
  rw [weightedFourierFun, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right abs_frequencyWeight_le (norm_nonneg _)

private def weightedFourierValue (hb : Bornology.IsBounded (Ω : Set Point)) (s : ℝ) (u : L2 Ω) :
    L2 (lowFrequencies s) := (memLp_weightedFourierFun hb s u).toLp _

private theorem weightedFourierValue_ae (hb : Bornology.IsBounded (Ω : Set Point)) (s : ℝ) (u : L2 Ω) :
    weightedFourierValue hb s u =ᵐ[volume.restrict (lowFrequencies s : Set Point)] weightedFourierFun s u :=
  (memLp_weightedFourierFun hb s u).coeFn_toLp

private def weightedFourierLinearMap (hb : Bornology.IsBounded (Ω : Set Point)) (s : ℝ) :
    L2 Ω →ₗ[ℂ] L2 (lowFrequencies s) where
  toFun := weightedFourierValue hb s
  map_add' u v := by
    apply Lp.ext
    filter_upwards [weightedFourierValue_ae hb s (u + v), weightedFourierValue_ae hb s u,
      weightedFourierValue_ae hb s v, Lp.coeFn_add (weightedFourierValue hb s u) (weightedFourierValue hb s v)]
      with η h₁ h₂ h₃ h₄
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    simp only [weightedFourierFun, fourierOfDomain_eq_inner_planeWave hb, inner_add_right, mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [weightedFourierValue_ae hb s (c • u), weightedFourierValue_ae hb s u,
      Lp.coeFn_smul c (weightedFourierValue hb s u)] with η h₁ h₂ h₃
    simp only [RingHom.id_apply]
    rw [h₁, h₃, Pi.smul_apply, h₂]
    simp only [weightedFourierFun, fourierOfDomain_eq_inner_planeWave hb, inner_smul_right,
      smul_eq_mul]
    ring

private theorem norm_sq_weightedFourierValue (hb : Bornology.IsBounded (Ω : Set Point)) (s : ℝ) (u : L2 Ω) :
    ‖weightedFourierValue hb s u‖ ^ 2 =
      ∫ η in (lowFrequencies s : Set Point), (s - frequencyEnergy η) * ‖fourierOfDomain u η‖ ^ 2 := by
  rw [← integral_sq_norm_L2]
  apply integral_congr_ae
  filter_upwards [weightedFourierValue_ae hb s u, ae_restrict_mem (lowFrequencies s).isOpen.measurableSet]
    with η hη hηs
  rw [hη, weightedFourierFun, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    frequencyWeight_sq hηs]

private theorem norm_weightedFourierValue_le (hb : Bornology.IsBounded (Ω : Set Point)) (s : ℝ) (u : L2 Ω) :
    ‖weightedFourierValue hb s u‖ ≤ Real.sqrt (max s 0) * ‖u‖ := by
  let S := (lowFrequencies s : Set Point)
  let f := fun η => ‖fourierOfDomain u η‖ ^ 2
  let g := fun η => (s - frequencyEnergy η) * f η
  have hf : Integrable f := (memLp_two_iff_integrable_sq_norm (fourierOfDomain_memLp hb u).aestronglyMeasurable).mp
    (fourierOfDomain_memLp hb u)
  have hg : Integrable g (volume.restrict S) := by
    have hi := memLp_weightedFourierFun hb s u
    apply ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi).congr
    filter_upwards [ae_restrict_mem (lowFrequencies s).isOpen.measurableSet] with η hη
    change ‖weightedFourierFun s u η‖ ^ 2 = g η
    rw [weightedFourierFun, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      frequencyWeight_sq hη]
  have hbound : (∫ η in S, g η) ≤ ∫ η in S, max s 0 * f η := by
    apply integral_mono_ae hg ((hf.const_mul (max s 0)).integrableOn (s := S))
    exact Eventually.of_forall fun η => mul_le_mul_of_nonneg_right
      ((sub_le_self _ (sq_nonneg _)).trans (le_max_left _ _)) (sq_nonneg _)
  have hrestrict : (∫ η in S, f η) ≤ ∫ η, f η :=
    setIntegral_le_integral hf (Eventually.of_forall fun _ => sq_nonneg _)
  have hnorm : ‖weightedFourierValue hb s u‖ ^ 2 ≤ (Real.sqrt (max s 0) * ‖u‖) ^ 2 := by
    rw [norm_sq_weightedFourierValue hb s u, mul_pow, Real.sq_sqrt (le_max_right _ _)]
    refine hbound.trans ?_
    rw [integral_const_mul, ← integral_sq_norm_fourierOfDomain hb u]
    exact mul_le_mul_of_nonneg_left hrestrict (le_max_right _ _)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnorm

/-- The Fourier transform of the zero extension, restricted to the frequency
ball and multiplied by `√(s - |K|²)`. -/
def weightedFourierRestriction (hb : Bornology.IsBounded (Ω : Set Point)) (s : ℝ) :
    L2 Ω →L[ℂ] L2 (lowFrequencies s) :=
  (weightedFourierLinearMap hb s).mkContinuous (Real.sqrt (max s 0)) (norm_weightedFourierValue_le hb s)

theorem weightedFourierRestriction_ae (hb : Bornology.IsBounded (Ω : Set Point)) (s : ℝ) (u : L2 Ω) :
    weightedFourierRestriction hb s u =ᵐ[volume.restrict (lowFrequencies s : Set Point)]
      (fun η => (frequencyWeight s η : ℂ) * fourierOfDomain u η) := weightedFourierValue_ae hb s u

theorem norm_sq_weightedFourierRestriction (hb : Bornology.IsBounded (Ω : Set Point)) (s : ℝ) (u : L2 Ω) :
    ‖weightedFourierRestriction hb s u‖ ^ 2 =
      ∫ η in (lowFrequencies s : Set Point), (s - frequencyEnergy η) * ‖fourierOfDomain u η‖ ^ 2 :=
  norm_sq_weightedFourierValue hb s u

end PlanarEigenvalueComparison
