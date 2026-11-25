module

public import PlanarEigenvalueComparison.Sobolev
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Strong continuity of translations and their averages on global `L²` -/

@[expose] public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace PlanarEigenvalueComparison

abbrev WholePlane := (⊤ : Opens Point)

abbrev wholePlaneMeasure : Measure Point := volume.restrict (WholePlane : Set Point)

theorem wholePlaneMeasure_eq_volume : wholePlaneMeasure = volume := by
  change (volume : Measure Point).restrict univ = volume
  exact Measure.restrict_univ

theorem integral_wholePlane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Point → E) :
    (∫ x, f x ∂wholePlaneMeasure) = ∫ x, f x :=
  congrArg (fun μ : Measure Point => ∫ x, f x ∂μ) wholePlaneMeasure_eq_volume

theorem locallyIntegrable_globalL2 (u : L2 WholePlane) : LocallyIntegrable (u : Point → ℂ) volume := by
  have h : LocallyIntegrable (u : Point → ℂ) wholePlaneMeasure := (Lp.memLp u).locallyIntegrable (by norm_num)
  exact Eq.mp (congrArg (fun μ : Measure Point => LocallyIntegrable (u : Point → ℂ) μ) wholePlaneMeasure_eq_volume) h

private def translationMap (a : Point) : C(Point, Point) := ⟨fun x => x - a, continuous_id.sub continuous_const⟩

private theorem measurePreserving_translationMap (a : Point) :
    MeasurePreserving (translationMap a) wholePlaneMeasure wholePlaneMeasure := by
  rw [wholePlaneMeasure_eq_volume]
  exact measurePreserving_add_right volume (-a)

/-- Translation by `a` of a global square-integrable function. -/
@[no_expose]
def translateGlobalL2 (a : Point) : L2 WholePlane →ₗᵢ[ℂ] L2 WholePlane :=
  Lp.compMeasurePreservingₗᵢ ℂ (translationMap a) (measurePreserving_translationMap a)

theorem translateGlobalL2_ae (a : Point) (u : L2 WholePlane) :
    translateGlobalL2 a u =ᵐ[wholePlaneMeasure] fun x => u (x - a) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_translationMap a)

theorem translateGlobalL2_zero (u : L2 WholePlane) : translateGlobalL2 0 u = u := by
  apply Lp.ext
  exact (translateGlobalL2_ae 0 u).mono fun x hx => by simpa only [sub_zero] using hx

theorem continuous_translateGlobalL2 (u : L2 WholePlane) : Continuous (fun a => translateGlobalL2 a u) := by
  have h : Continuous translationMap := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.sub continuous_fst
  exact Continuous.compMeasurePreservingLp (continuous_const (y := u)) h measurePreserving_translationMap (by norm_num)

/-- The average of translates against a real smoothing kernel. -/
def averageGlobalL2 (ρ : Point → ℝ) (u : L2 WholePlane) : L2 WholePlane :=
  ∫ a, ρ a • translateGlobalL2 a u

theorem integrable_translateGlobalL2_smul {ρ : Point → ℝ} (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) (u : L2 WholePlane) : Integrable (fun a => ρ a • translateGlobalL2 a u) :=
  (hρ.smul (continuous_translateGlobalL2 u)).integrable_of_hasCompactSupport
    (hc.mono (Function.support_smul_subset_left ρ (fun a => translateGlobalL2 a u)))

set_option maxHeartbeats 850000 in
theorem norm_averageGlobalL2_sub_le {ρ : Point → ℝ} (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (hρ₀ : ∀ a, 0 ≤ ρ a) (hρ₁ : (∫ a, ρ a) = 1) (u : L2 WholePlane) {ε : ℝ}
    (hε : ∀ a ∈ tsupport ρ, ‖translateGlobalL2 a u - u‖ ≤ ε) : ‖averageGlobalL2 ρ u - u‖ ≤ ε := by
  have hI := integrable_translateGlobalL2_smul hρ hc u
  have hIρ : Integrable ρ (volume : Measure Point) := hρ.integrable_of_hasCompactSupport hc
  have hu : u = ∫ a, ρ a • u := by rw [integral_smul_const, hρ₁, one_smul]
  have hdiff : averageGlobalL2 ρ u - u = ∫ a, ρ a • (translateGlobalL2 a u - u) := by
    simp_rw [smul_sub]
    rw [integral_sub hI (hIρ.smul_const u), ← hu]
    rfl
  rw [hdiff]
  apply (norm_integral_le_integral_norm _).trans
  have hInt : Integrable (fun a => ρ a • (translateGlobalL2 a u - u)) := by
    simp_rw [smul_sub]
    exact hI.sub (hIρ.smul_const _)
  have h := integral_mono_ae hInt.norm (hIρ.mul_const ε) (Eventually.of_forall fun a => ?_)
  · rw [integral_mul_const, hρ₁, one_mul] at h
    exact h
  · change ‖ρ a • (translateGlobalL2 a u - u)‖ ≤ ρ a * ε
    rw [norm_smul, Real.norm_of_nonneg (hρ₀ a)]
    by_cases ha : a ∈ tsupport ρ
    · exact mul_le_mul_of_nonneg_left (hε a ha) (hρ₀ a)
    · rw [image_eq_zero_of_notMem_tsupport ha, zero_mul, zero_mul]

end PlanarEigenvalueComparison
