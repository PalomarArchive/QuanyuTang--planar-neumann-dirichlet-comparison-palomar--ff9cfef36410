module

public import NeumannProduct.TranslationEstimate
public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

/-!
# Local approximation by mollification

An inward translation of the kernel permits the usual mollifier estimate
near a Lipschitz boundary. Density of smooth tests transfers the pairing
estimate to the actual norm on each open piece.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Distributions InnerProductSpace

namespace NeumannProduct

variable {n : ℕ} {Ω W : Opens (Point n)}

/-- Convolution of a real kernel with the extension of a function to ambient space. -/
def mollify (ρ U : Point n → ℝ) : Point n → ℝ :=
  convolution ρ U (ContinuousLinearMap.lsmul ℝ ℝ) volume

theorem integrable_extendZero (hfin : volume (Ω : Set (Point n)) ≠ ⊤) (u : L2 Ω) :
    Integrable (extendZero Ω u) := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set (Point n))) := isFiniteMeasure_restrict.mpr hfin
  exact (integrable_indicator_iff Ω.isOpen.measurableSet).mpr ((Lp.memLp u).integrable one_le_two)

private theorem pairing_mollification_le {u : L2 Ω} {g : GradientL2 Ω}
    (hg : IsWeakGradient u g) (hU : Integrable (extendZero Ω u)) (φ : 𝓓(W, ℝ))
    {ρ : Point n → ℝ} (hρc : Continuous ρ) (hρs : HasCompactSupport ρ)
    (hρ0 : ∀ z, 0 ≤ ρ z) (hρ1 : ∫ z, ρ z = 1) {R : ℝ} (hR : ∀ z ∈ tsupport ρ, ‖z‖ ≤ R)
    (hseg : ∀ t ∈ W, ∀ z ∈ tsupport ρ, ∀ s ∈ Icc (0 : ℝ) 1, t - s • z ∈ Ω) :
    ‖∫ x, (extendZero Ω u x - mollify ρ (extendZero Ω u) x) * φ x‖ ≤
      R * (∑ i, ‖g i‖) * ambientL2Norm φ := by
  let U := extendZero Ω u
  have hρi : Integrable ρ (volume : Measure (Point n)) := hρc.integrable_of_hasCompactSupport hρs
  have hmc : Continuous (mollify ρ U) :=
    hρs.continuous_convolution_left _ hρc hU.locallyIntegrable
  have hmφ : Integrable (fun x => mollify ρ U x * φ x) :=
    (hmc.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have hUφ (z : Point n) : Integrable (fun x => U x * φ (x + z)) :=
    hU.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (φ.continuous.comp (continuous_id.add continuous_const))
      (φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight z))
  let F (x z : Point n) := ρ z • U (x - z) * φ x
  have hFint : Integrable (Function.uncurry F) (volume.prod volume) := by
    have h₁ := Integrable.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ)
      (μ := (volume : Measure (Point n))) (ν := volume) hρi hU
    obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
    change Integrable (fun p : Point n × Point n => ρ p.2 • extendZero Ω u (p.1 - p.2) * φ p.1)
      (volume.prod volume)
    simpa only [ContinuousLinearMap.lsmul_apply] using
      h₁.mul_bdd (c := M) (g := fun p => φ p.1)
        (φ.continuous.comp continuous_fst).aestronglyMeasurable
        (Eventually.of_forall fun p => hM p.1)
  have hG (z : Point n) : ∫ x, F x z = ρ z • ∫ x, U x * φ (x + z) := by
    simp only [F]
    simp_rw [smul_mul_assoc]
    rw [integral_smul]
    congr 1
    simpa using integral_sub_right_eq_self (μ := volume) (fun x => U x * φ (x + z)) z
  have hGi : Integrable (fun z => ρ z • ∫ x, U x * φ (x + z)) :=
    hFint.integral_prod_right.congr (Eventually.of_forall hG)
  have hm : ∫ x, mollify ρ U x * φ x = ∫ z, ρ z • ∫ x, U x * φ (x + z) := by
    have h (x : Point n) : mollify ρ U x * φ x = ∫ z, F x z := by
      simp only [mollify, convolution_def, F, ContinuousLinearMap.lsmul_apply]
      rw [integral_mul_const]
    simp_rw [h]
    rw [integral_integral_swap hFint]
    exact integral_congr_ae (Eventually.of_forall hG)
  have hu : ∫ x, U x * φ x = ∫ z, ρ z • ∫ x, U x * φ x := by
    rw [integral_smul_const, hρ1, one_smul]
  have he : Integrable (fun x => U x * φ x) := by simpa using hUφ 0
  have hdiff : ∫ x, (U x - mollify ρ U x) * φ x =
      -∫ z, ρ z • ∫ x, U x * (φ (x + z) - φ x) := by
    simp_rw [sub_mul]
    rw [integral_sub he hmφ, hm, hu, ← integral_sub (hρi.smul_const _) hGi, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [mul_sub]
    rw [integral_sub (hUφ z) he, smul_sub, ← smul_sub]
    simp only [smul_sub, neg_sub]
  change ‖∫ x, (U x - mollify ρ U x) * φ x‖ ≤ _
  rw [hdiff, norm_neg]
  let C := R * (∑ i, ‖g i‖) * ambientL2Norm φ
  calc
    _ ≤ ∫ z, ρ z * C := by
      refine norm_integral_le_of_norm_le (hρi.mul_const C) (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ tsupport ρ
      · rw [norm_smul, Real.norm_of_nonneg (hρ0 z)]
        apply mul_le_mul_of_nonneg_left _ (hρ0 z)
        refine (pairing_translation_le hg φ z (fun s hs t ht => hseg t ht z hz s hs)).trans ?_
        unfold C ambientL2Norm
        gcongr
        exact hR z hz
      · simp [image_eq_zero_of_notMem_tsupport hz]
    _ = C := by rw [integral_mul_const, hρ1, one_mul]

private theorem ambientL2Norm_test (φ : 𝓓(W, ℝ)) :
    ambientL2Norm φ = ‖testLpLinear W φ‖ := by
  have h : (W : Set (Point n)).indicator (φ : Point n → ℝ) = φ := by
    exact Set.indicator_eq_self.mpr (Function.support_subset_iff'.2 fun x hx => φ.zero_on_compl hx)
  change (eLpNorm (φ : Point n → ℝ) 2 volume).toReal = ‖(testMemLp φ).toLp φ‖
  rw [Lp.norm_toLp, ← eLpNorm_indicator_eq_eLpNorm_restrict W.isOpen.measurableSet.nullMeasurableSet, h]

/-- The actual restricted (L²) error is bounded by the size of the translations times
the sum of the coordinate gradient norms. -/
theorem approximation_on_open {u : L2 Ω} {g : GradientL2 Ω}
    (hg : IsWeakGradient u g) (hΩf : volume (Ω : Set (Point n)) ≠ ⊤)
    (hW : Bornology.IsBounded (W : Set (Point n))) {ρ : Point n → ℝ}
    (hρc : Continuous ρ) (hρs : HasCompactSupport ρ) (hρ0 : ∀ z, 0 ≤ ρ z)
    (hρ1 : ∫ z, ρ z = 1) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ z ∈ tsupport ρ, ‖z‖ ≤ R)
    (hseg : ∀ t ∈ W, ∀ z ∈ tsupport ρ, ∀ s ∈ Icc (0 : ℝ) 1, t - s • z ∈ Ω) :
    ∃ v : L2 W, (∀ᵐ x ∂volume.restrict (W : Set (Point n)),
      v x = extendZero Ω u x - mollify ρ (extendZero Ω u) x) ∧ ‖v‖ ≤ R * (∑ i, ‖g i‖) := by
  let U := extendZero Ω u
  have hU := integrable_extendZero hΩf u
  have hmc : Continuous (mollify ρ U) :=
    hρs.continuous_convolution_left _ hρc hU.locallyIntegrable
  have hM : MemLp (mollify ρ U) 2 (volume.restrict (W : Set (Point n))) := by
    let _ : IsFiniteMeasure (volume.restrict (W : Set (Point n))) :=
      isFiniteMeasure_restrict.mpr hW.measure_lt_top.ne
    obtain ⟨M, hM⟩ := hW.isCompact_closure.exists_bound_of_continuousOn (f := mollify ρ U) hmc.continuousOn
    exact MemLp.of_bound hmc.aestronglyMeasurable M
      ((ae_restrict_mem W.isOpen.measurableSet).mono fun x hx => hM x (subset_closure hx))
  have hf : MemLp (fun x => U x - mollify ρ U x) 2 (volume.restrict (W : Set (Point n))) :=
    ((memLp_extendZero Ω u).restrict _).sub hM
  let v : L2 W := hf.toLp _
  refine ⟨v, hf.coeFn_toLp, ?_⟩
  let C : ℝ := R * ∑ i, ‖g i‖
  have htest (φ : 𝓓(W, ℝ)) : ‖⟪v, testLpLinear W φ⟫_ℝ‖ ≤ C * ‖testLpLinear W φ‖ := by
    have heq : ⟪v, testLpLinear W φ⟫_ℝ = ∫ x, (U x - mollify ρ U x) * φ x := by
      change ⟪v, testLp φ⟫_ℝ = _
      rw [inner_testLp]
      calc
        _ = ∫ x in (W : Set (Point n)), (U x - mollify ρ U x) * φ x := by
          apply integral_congr_ae
          filter_upwards [hf.coeFn_toLp] with x hx
          change v x = _ at hx
          rw [hx]
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [φ.zero_on_compl hx]
    rw [heq, ← ambientL2Norm_test]
    simpa only [C, mul_assoc] using pairing_mollification_le hg hU φ hρc hρs hρ0 hρ1 hR hseg
  have hclosed : IsClosed {w : L2 W | ‖⟪v, w⟫_ℝ‖ ≤ C * ‖w‖} :=
    isClosed_le ((continuous_const.inner continuous_id).norm) (continuous_const.mul continuous_norm)
  have hv : ‖⟪v, v⟫_ℝ‖ ≤ C * ‖v‖ :=
    (denseRange_testLp W).induction_on (p := fun w => ‖⟪v, w⟫_ℝ‖ ≤ C * ‖w‖) v hclosed htest
  rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _), pow_two] at hv
  by_cases hz : v = 0
  · rw [hz, norm_zero]
    exact mul_nonneg hR0 (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  · exact le_of_mul_le_mul_right hv (norm_pos_iff.mpr hz)

end NeumannProduct
