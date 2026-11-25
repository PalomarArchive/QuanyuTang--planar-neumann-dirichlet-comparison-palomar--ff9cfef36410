module

public import NeumannProduct.WeakNeumann
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Translation estimates for weak Sobolev functions

The argument pairs each translation difference with a smooth test function.
All translated test functions are supported in the domain when their
segments stay inside it. This adapts the translation estimate in
`RequestProject/MollifierEstimate.lean` of the planar Neumann Pólya project
of Quanyu Tang and Zuoqin Wang to the real problem in arbitrary dimension.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped BigOperators ContDiff Distributions InnerProductSpace Topology

namespace NeumannProduct

variable {n : ℕ}

/-- Extension of a square-integrable function by zero outside the domain. -/
def extendZero (Ω : Opens (Point n)) (u : L2 Ω) : Point n → ℝ :=
  (Ω : Set (Point n)).indicator (fun x => u x)

theorem memLp_extendZero (Ω : Opens (Point n)) (u : L2 Ω) : MemLp (extendZero Ω u) 2 volume :=
  (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 (Lp.memLp u)

/-- The real norm associated to the Lebesgue `L²` seminorm. -/
def ambientL2Norm (f : Point n → ℝ) : ℝ := (eLpNorm f 2 volume).toReal

private theorem norm_setIntegral_mul_le {Ω : Opens (Point n)} (g : L2 Ω) {ψ : Point n → ℝ}
    (hψ : MemLp ψ 2 volume) : ‖∫ x in (Ω : Set (Point n)), g x * ψ x‖ ≤ ‖g‖ * ambientL2Norm ψ := by
  let Ψ : L2 Ω := (hψ.restrict _).toLp ψ
  have hinner : (∫ x in (Ω : Set (Point n)), g x * ψ x) = ⟪g, Ψ⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hψ.restrict (Ω : Set (Point n))).coeFn_toLp] with x hx
    simp only [Ψ, hx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  rw [hinner]
  apply (norm_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg g)
  rw [show Ψ = (hψ.restrict _).toLp ψ from rfl, Lp.norm_toLp, ambientL2Norm]
  exact ENNReal.toReal_mono hψ.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)

private def shiftedTest {Ω W : Opens (Point n)} (φ : 𝓓(W, ℝ)) (a : Point n)
    (h : ∀ t ∈ tsupport φ, t - a ∈ Ω) : 𝓓(Ω, ℝ) :=
  ⟨fun t => φ (t + a), φ.contDiff.comp (contDiff_id.add contDiff_const),
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight a),
    fun t ht => by
      have hmem := tsupport_comp_subset_preimage (φ : Point n → ℝ) (f := fun t => t + a)
        (continuous_id.add continuous_const) ht
      simpa using h (t + a) hmem⟩

/-- The weak directional identity written using zero extension and ambient integrals. -/
theorem integral_extendZero_directional {Ω : Opens (Point n)} {u : L2 Ω} {g : GradientL2 Ω}
    (h : IsWeakGradient u g) (φ : 𝓓(Ω, ℝ)) (z : Point n) :
    (∫ t, extendZero Ω u t * fderiv ℝ φ t z) =
      -(∑ i, z i * ∫ t in (Ω : Set (Point n)), g i t * φ t) := by
  rw [← h.integral_directional, ← integral_indicator Ω.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Ω <;> simp [extendZero, ht]

/-- The norm of the pairing with a translation difference, provided all translated
test functions along the segment have support inside `Ω`. -/
theorem pairing_translation_le {Ω W : Opens (Point n)} {u : L2 Ω} {g : GradientL2 Ω}
    (hg : IsWeakGradient u g) (φ : 𝓓(W, ℝ)) (z : Point n)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ W, t - s • z ∈ Ω) :
    ‖∫ t, extendZero Ω u t * (φ (t + z) - φ t)‖ ≤ ‖z‖ * (∑ i, ‖g i‖) * ambientL2Norm φ := by
  let D (t : Point n) (s : ℝ) := fderiv ℝ φ (t + s • z) z
  have hDc : Continuous (fun p : Point n × ℝ => D p.1 p.2) :=
    ((φ.contDiff.continuous_fderiv (by simp)).comp (continuous_fst.add
      (continuous_snd.smul continuous_const))).clm_apply continuous_const
  have hftc (t : Point n) : φ (t + z) - φ t = ∫ s in (0 : ℝ)..1, D t s := by
    have hderiv (s : ℝ) (_ : s ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun s : ℝ => φ (t + s • z)) (D t s) s := by
      have h₁ : HasDerivAt (fun s : ℝ => t + s • z) z s := by
        simpa using HasDerivAt.const_add t ((hasDerivAt_id s).smul_const z)
      exact ((φ.contDiff.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s h₁
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hDc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    simp
  let B := ‖z‖ * (∑ i, ‖g i‖) * ambientL2Norm φ
  have hinner (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖∫ t, extendZero Ω u t * D t s‖ ≤ B := by
    let ψ := shiftedTest φ (s • z) (fun t ht => hseg s hs t (φ.tsupport_subset ht))
    have hfd (t : Point n) : fderiv ℝ ψ t = fderiv ℝ φ (t + s • z) := fderiv_comp_add_right _
    have heq := integral_extendZero_directional hg ψ z
    simp only [hfd] at heq
    change ‖∫ t, extendZero Ω u t * fderiv ℝ φ (t + s • z) z‖ ≤ B
    rw [heq, norm_neg]
    have hψ : MemLp (ψ : Point n → ℝ) 2 volume := ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
    have hn : ambientL2Norm ψ = ambientL2Norm φ := by
      unfold ambientL2Norm
      congr 1
      exact eLpNorm_comp_measurePreserving φ.continuous.aestronglyMeasurable
        (measurePreserving_add_right volume (s • z))
    have hbound (i : Fin n) : ‖z i * ∫ t in (Ω : Set (Point n)), g i t * ψ t‖ ≤
        ‖z‖ * ‖g i‖ * ambientL2Norm φ := by
      have hi := norm_setIntegral_mul_le (g i) hψ
      rw [hn] at hi
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (PiLp.norm_apply_le z i) hi (norm_nonneg _) (norm_nonneg _)
    exact (norm_sum_le _ _).trans (by
      simp only [B, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hbound i)
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hU : LocallyIntegrable (extendZero Ω u) volume := (memLp_extendZero Ω u).locallyIntegrable (by norm_num)
  let L : Set (Point n) := (fun p : Point n × ℝ => p.1 - p.2 • z) '' (tsupport φ ×ˢ Icc 0 1)
  have hL : IsCompact L := (φ.hasCompactSupport.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨M, hM⟩ := (φ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (φ.contDiff.continuous_fderiv (by simp))
  have hDb (t : Point n) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖D t s‖ ≤ M * ‖z‖ * ‖L.indicator (fun _ => (1 : ℝ)) t‖ := by
    by_cases ht : t ∈ L
    · simp only [ht, indicator_of_mem, norm_one, mul_one]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg z))
    · have hzero : t + s • z ∉ tsupport (fderiv ℝ φ) := fun h =>
        ht ⟨(t + s • z, s), ⟨tsupport_fderiv_subset ℝ h, hs⟩, by simp⟩
      simp only [D]
      rw [image_eq_zero_of_notMem_tsupport hzero]
      simp [ht]
  have hint : Integrable (fun p : Point n × ℝ => extendZero Ω u p.1 * D p.1 p.2) (volume.prod ν) := by
    have hLU : Integrable (fun t => M * ‖z‖ * ‖L.indicator (extendZero Ω u) t‖) :=
      (((integrable_indicator_iff hL.measurableSet).mpr (hU.integrableOn_isCompact hL)).norm.const_mul _)
    refine (hLU.comp_fst ν).mono' (hU.aestronglyMeasurable.comp_fst.mul hDc.aestronglyMeasurable) ?_
    have hae : ∀ᵐ p ∂((volume : Measure (Point n)).prod ν), p.2 ∈ Ioc (0 : ℝ) 1 := by
      rw [ae_iff]
      have hset : {p : Point n × ℝ | p.2 ∉ Ioc (0 : ℝ) 1} = univ ×ˢ (Ioc (0 : ℝ) 1)ᶜ := by ext; simp
      rw [hset, Measure.prod_prod]
      simp [ν]
    filter_upwards [hae] with p hp
    have hd := hDb p.1 p.2 (Ioc_subset_Icc_self hp)
    by_cases ht : p.1 ∈ L
    · simpa only [indicator_of_mem ht, norm_one, mul_one, one_mul, norm_mul, mul_comm (M * ‖z‖)] using
        mul_le_mul_of_nonneg_left hd (norm_nonneg (extendZero Ω u p.1))
    · simp only [indicator_of_notMem ht, norm_zero, mul_zero] at hd
      simp [ht, norm_le_zero_iff.mp hd]
  have hswap : (∫ t, extendZero Ω u t * (φ (t + z) - φ t)) =
      ∫ s in Ioc (0 : ℝ) 1, ∫ t, extendZero Ω u t * D t s := by
    simp_rw [hftc, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
    exact integral_integral_swap hint
  rw [hswap]
  calc
    _ ≤ B * (volume (Ioc (0 : ℝ) 1)).toReal :=
      norm_setIntegral_le_of_norm_le_const (by simp) (fun s hs => hinner s (Ioc_subset_Icc_self hs))
    _ = B := by simp

end NeumannProduct
