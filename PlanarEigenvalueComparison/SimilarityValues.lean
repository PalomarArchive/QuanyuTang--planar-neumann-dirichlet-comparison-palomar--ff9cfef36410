/- The transport argument adapts NeumannProduct.SimilarityWeak (Apache-2.0). -/
module

public import NeumannProduct.Similarity
public import PlanarEigenvalueComparison.Laplacian
public import PlanarEigenvalueComparison.WeakTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Transport of square-integrable functions and smooth tests -/

public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace

namespace PlanarEigenvalueComparison

variable (S : NeumannProduct.Similarity 2) (Ω : Opens Point)

theorem integral_similarity_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Point → E) :
    (∫ x in (Ω : Set Point), f (S.homeomorph x)) =
      ((S.scale ^ 2)⁻¹ : ℝ) • ∫ y in (S.imageDomain Ω : Set Point), f y := by
  have h := S.homeomorph.toMeasurableEquiv.measurableEmbedding.integral_map
    (μ := volume.restrict (Ω : Set Point)) f
  change (∫ y, f y ∂Measure.map S.homeomorph (volume.restrict (Ω : Set Point))) =
    (∫ x in (Ω : Set Point), f (S.homeomorph x)) at h
  rw [← h, S.map_restrict_volume, integral_smul_measure, NeumannProduct.Similarity.density,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _))]

theorem ae_similarity_pullback {p : Point → Prop}
    (h : ∀ᵐ y ∂volume.restrict (S.imageDomain Ω : Set Point), p y) :
    ∀ᵐ x ∂volume.restrict (Ω : Set Point), p (S.homeomorph x) := by
  apply S.homeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff.mp
  change ∀ᵐ x ∂Measure.map S.homeomorph (volume.restrict (Ω : Set Point)), p x
  rw [S.map_restrict_volume, ae_iff, Measure.smul_apply, ae_iff.mp h, smul_zero]

private theorem memLp_similarity_pullback (u : L2 (S.imageDomain Ω)) :
    MemLp (fun x => u (S.homeomorph x)) 2 (volume.restrict (Ω : Set Point)) := by
  have h := (Lp.memLp u).smul_measure S.density_ne_top
  rw [← S.map_restrict_volume Ω] at h
  exact h.comp_of_map S.homeomorph.continuous.measurable.aemeasurable

private def similarityL2Value (u : L2 (S.imageDomain Ω)) : L2 Ω := (memLp_similarity_pullback S Ω u).toLp _

private theorem similarityL2Value_ae (u : L2 (S.imageDomain Ω)) :
    similarityL2Value S Ω u =ᵐ[volume.restrict (Ω : Set Point)] fun x => u (S.homeomorph x) :=
  (memLp_similarity_pullback S Ω u).coeFn_toLp

private theorem inner_similarityL2Value (u v : L2 (S.imageDomain Ω)) :
    ⟪similarityL2Value S Ω u, similarityL2Value S Ω v⟫_ℂ = ((S.scale ^ 2)⁻¹ : ℝ) • ⟪u, v⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_similarity_pullback S Ω]
  apply integral_congr_ae
  filter_upwards [similarityL2Value_ae S Ω u, similarityL2Value_ae S Ω v] with x hx hy
  rw [hx, hy]

private def similarityL2Linear : L2 (S.imageDomain Ω) →ₗ[ℂ] L2 Ω where
  toFun := similarityL2Value S Ω
  map_add' u v := by
    apply Lp.ext
    filter_upwards [similarityL2Value_ae S Ω (u + v), similarityL2Value_ae S Ω u, similarityL2Value_ae S Ω v,
      Lp.coeFn_add (similarityL2Value S Ω u) (similarityL2Value S Ω v),
      ae_similarity_pullback S Ω (Lp.coeFn_add u v)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, h₅, Pi.add_apply, Pi.add_apply, h₂, h₃]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [similarityL2Value_ae S Ω (c • u), similarityL2Value_ae S Ω u,
      Lp.coeFn_smul c (similarityL2Value S Ω u), ae_similarity_pullback S Ω (Lp.coeFn_smul c u)]
      with x h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply]
    rw [h₁, h₃, h₄, Pi.smul_apply, Pi.smul_apply, h₂]

/-- Pullback of `L²` functions along a planar similarity. -/
def similarityPullbackL2 : L2 (S.imageDomain Ω) →L[ℂ] L2 Ω :=
  (similarityL2Linear S Ω).mkContinuous (S.scale⁻¹) fun u => by
    change ‖similarityL2Value S Ω u‖ ≤ S.scale⁻¹ * ‖u‖
    have he := congrArg Complex.re (inner_similarityL2Value S Ω u u)
    have hself {U : Opens Point} (g : L2 U) : ⟪g, g⟫_ℂ = ((‖g‖ ^ 2 : ℝ) : ℂ) :=
      (inner_self_eq_norm_sq_to_K g).trans (Complex.ofReal_pow _ _).symm
    rw [hself, hself, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at he
    have hs : ‖similarityL2Value S Ω u‖ ^ 2 ≤ (S.scale⁻¹ * ‖u‖) ^ 2 := by
      rw [he, mul_pow, inv_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr S.scale_pos.le) (norm_nonneg _))).mp hs

theorem similarityPullbackL2_ae (u : L2 (S.imageDomain Ω)) :
    similarityPullbackL2 S Ω u =ᵐ[volume.restrict (Ω : Set Point)] fun x => u (S.homeomorph x) :=
  similarityL2Value_ae S Ω u

theorem inner_similarityPullbackL2 (u v : L2 (S.imageDomain Ω)) :
    ⟪similarityPullbackL2 S Ω u, similarityPullbackL2 S Ω v⟫_ℂ = ((S.scale ^ 2)⁻¹ : ℝ) • ⟪u, v⟫_ℂ :=
  inner_similarityL2Value S Ω u v

/-- A transported test function on the image of the domain. -/
def similarityPushTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : 𝓓(Ω, E)) : 𝓓(S.imageDomain Ω, E) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (S.homeomorph.symm : Point → Point) := by
    rw [show (S.homeomorph.symm : Point → Point) =
      fun x => S.scale⁻¹ • S.orthogonal.symm (x - S.translation) from funext S.homeomorph_symm_apply]
    exact (S.orthogonal.symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_id.sub contDiff_const)).const_smul _
  refine ⟨(φ : Point → E) ∘ S.homeomorph.symm, φ.contDiff.comp hd, φ.hasCompactSupport.comp_homeomorph S.homeomorph.symm,
    fun y hy => ⟨S.homeomorph.symm y, φ.tsupport_subset ?_, S.homeomorph.apply_symm_apply y⟩⟩
  exact tsupport_comp_subset_preimage (φ : Point → E) S.homeomorph.symm.continuous hy

theorem coe_similarityPushTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : 𝓓(Ω, E)) : (similarityPushTest S Ω φ : Point → E) = φ ∘ S.homeomorph.symm := by
  unfold similarityPushTest
  rfl

theorem similarityPushTest_homeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : 𝓓(Ω, E)) (x : Point) : similarityPushTest S Ω φ (S.homeomorph x) = φ x :=
  congrArg φ (S.homeomorph.symm_apply_apply x)

theorem fderiv_similarityPushTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : 𝓓(Ω, E)) (x v : Point) :
    fderiv ℝ (similarityPushTest S Ω φ) (S.homeomorph x) (S.orthogonal v) = S.scale⁻¹ • fderiv ℝ φ x v := by
  let y := S.homeomorph x
  let e := S.orthogonal.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have he : HasFDerivAt (S.homeomorph.symm : Point → Point) (S.scale⁻¹ • e) y := by
    have h := (e.hasFDerivAt (x := y - S.translation)).comp y ((hasFDerivAt_id y).sub_const S.translation)
    convert h.const_smul S.scale⁻¹ using 1
    · exact funext S.homeomorph_symm_apply
    · ext w
      simp [e]
  have h := ((φ.contDiff.differentiable (by simp) (S.homeomorph.symm y)).hasFDerivAt).comp y he
  change HasFDerivAt (similarityPushTest S Ω φ : Point → E) _ y at h
  rw [h.fderiv]
  simp only [y, ContinuousLinearMap.comp_apply, smul_apply, e, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.symm_apply_apply, map_smul,
    Homeomorph.symm_apply_apply]

end PlanarEigenvalueComparison
