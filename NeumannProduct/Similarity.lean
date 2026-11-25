module

public import NeumannProduct.WeakNeumann
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Tactic

/-!
# Similarities and Lebesgue measure

A similarity applies a linear isometry, a positive scalar dilation and a
translation. The change of variables is stated both globally and for the
restricted measures of the two domains.
-/

@[expose] public noncomputable section

open Set MeasureTheory TopologicalSpace Metric
open scoped ENNReal

namespace NeumannProduct

/-- An affine similarity of real Euclidean space with positive dilation factor. -/
structure Similarity (n : ℕ) where
  orthogonal : Point n ≃ₗᵢ[ℝ] Point n
  scale : ℝ
  scale_pos : 0 < scale
  translation : Point n

namespace Similarity

variable {n : ℕ}

/-- The homeomorphism induced by the affine similarity. -/
def homeomorph (S : Similarity n) : Point n ≃ₜ Point n :=
  (S.orthogonal.toHomeomorph.trans (Homeomorph.smulOfNeZero S.scale S.scale_pos.ne')).trans
    (Homeomorph.addRight S.translation)

@[simp] theorem homeomorph_apply (S : Similarity n) (x : Point n) :
    S.homeomorph x = S.scale • S.orthogonal x + S.translation := rfl

theorem homeomorph_symm_apply (S : Similarity n) (x : Point n) :
    S.homeomorph.symm x = S.scale⁻¹ • S.orthogonal.symm (x - S.translation) := by
  change S.orthogonal.symm (S.scale⁻¹ • (x - S.translation)) = _
  exact map_smul S.orthogonal.symm _ _

theorem dist_homeomorph (S : Similarity n) (x y : Point n) :
    dist (S.homeomorph x) (S.homeomorph y) = S.scale * dist x y := by
  simp only [homeomorph_apply, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub,
    norm_smul, Real.norm_of_nonneg S.scale_pos.le, LinearIsometryEquiv.norm_map]

theorem lipschitzWith_homeomorph (S : Similarity n) :
    LipschitzWith (⟨S.scale, S.scale_pos.le⟩ : NNReal) S.homeomorph := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (S.dist_homeomorph x y).le

/-- The image open set of a similarity. -/
def imageDomain (S : Similarity n) (Ω : Opens (Point n)) : Opens (Point n) :=
  ⟨S.homeomorph '' (Ω : Set (Point n)), S.homeomorph.isOpenMap _ Ω.isOpen⟩

theorem preimage_imageDomain (S : Similarity n) (Ω : Opens (Point n)) :
    S.homeomorph ⁻¹' (S.imageDomain Ω : Set (Point n)) = Ω :=
  preimage_image_eq _ S.homeomorph.injective

theorem image_ball (S : Similarity n) (x : Point n) (r : ℝ) :
    S.homeomorph '' ball x r = ball (S.homeomorph x) (S.scale * r) := by
  ext y
  obtain ⟨z, rfl⟩ := S.homeomorph.surjective y
  rw [S.homeomorph.injective.mem_set_image, mem_ball, mem_ball, S.dist_homeomorph,
    mul_lt_mul_iff_right₀ S.scale_pos]

theorem hasLipschitzBoundary_imageDomain (S : Similarity n) (Ω : Opens (Point n))
    (hΩ : HasLipschitzBoundary (Ω : Set (Point n))) : HasLipschitzBoundary (S.imageDomain Ω : Set (Point n)) := by
  intro y hy
  change y ∈ frontier (S.homeomorph '' (Ω : Set (Point n))) at hy
  rw [← S.homeomorph.image_frontier] at hy
  obtain ⟨p, hp, rfl⟩ := hy
  obtain ⟨e, k, R, K, g, hR, hg, hLip, hChart⟩ := hΩ p hp
  let e' := S.orthogonal.symm.trans e
  let g' (z : EuclideanSpace ℝ {j : Fin n // j ≠ k}) := S.scale * g (S.scale⁻¹ • z)
  refine ⟨e', k, S.scale * R, K, g', mul_pos S.scale_pos hR, by simp [g', hg], ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx z hz
    have hpre (w : EuclideanSpace ℝ {j : Fin n // j ≠ k}) (hw : w ∈ ball 0 (S.scale * R)) :
        S.scale⁻¹ • w ∈ ball 0 R := by
      simp only [mem_ball, dist_zero_right] at hw ⊢
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr S.scale_pos.le), inv_mul_eq_div]
      exact (div_lt_iff₀ S.scale_pos).mpr (by simpa only [mul_comm] using hw)
    have h := hLip.dist_le_mul (S.scale⁻¹ • x) (hpre x hx) (S.scale⁻¹ • z) (hpre z hz)
    have hdist : dist (S.scale⁻¹ • x) (S.scale⁻¹ • z) = S.scale⁻¹ * dist x z := by
      simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr S.scale_pos.le)]
    rw [hdist] at h
    change dist (S.scale * g (S.scale⁻¹ • x)) (S.scale * g (S.scale⁻¹ • z)) ≤ _
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos S.scale_pos, ← Real.dist_eq]
    calc
      _ ≤ S.scale * (K * (S.scale⁻¹ * dist x z)) := mul_le_mul_of_nonneg_left h S.scale_pos.le
      _ = _ := by field_simp [S.scale_pos.ne']
  · intro y hy
    obtain ⟨x, rfl⟩ := S.homeomorph.surjective y
    have hx : x ∈ ball p R := by rw [mem_ball, S.dist_homeomorph, mul_lt_mul_iff_right₀ S.scale_pos] at hy; exact hy
    have he : e' (S.homeomorph x - S.homeomorph p) = S.scale • e (x - p) := by
      simp only [e', homeomorph_apply, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub,
        LinearIsometryEquiv.trans_apply, map_smul, LinearIsometryEquiv.symm_apply_apply]
    have ht : S.scale⁻¹ • tangent k (S.scale • e (x - p)) = tangent k (e (x - p)) := by
      change S.scale⁻¹ • (S.scale • tangent k (e (x - p))) = _
      rw [smul_smul, inv_mul_cancel₀ S.scale_pos.ne', one_smul]
    change S.homeomorph x ∈ S.homeomorph '' (Ω : Set (Point n)) ↔ _
    rw [S.homeomorph.injective.mem_set_image, hChart x hx, he]
    change _ ↔ S.scale * g (S.scale⁻¹ • tangent k (S.scale • e (x - p))) < S.scale * (e (x - p)) k
    rw [ht, mul_lt_mul_iff_right₀ S.scale_pos]

theorem isBoundedLipschitzDomain_imageDomain (S : Similarity n) (Ω : Opens (Point n))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Point n))) :
    IsBoundedLipschitzDomain (S.imageDomain Ω : Set (Point n)) :=
  ⟨(S.imageDomain Ω).isOpen, hΩ.2.1.image _ S.homeomorph.continuous.continuousOn,
    S.lipschitzWith_homeomorph.isBounded_image hΩ.2.2.1, S.hasLipschitzBoundary_imageDomain Ω hΩ.2.2.2⟩

/-- The density of the pushforward Lebesgue measure relative to Lebesgue measure. -/
def density (S : Similarity n) : ℝ≥0∞ := ENNReal.ofReal (S.scale ^ n)⁻¹

theorem density_ne_zero (S : Similarity n) : S.density ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos S.scale_pos _))).ne'

theorem density_ne_top (S : Similarity n) : S.density ≠ ⊤ := ENNReal.ofReal_ne_top

theorem map_volume (S : Similarity n) :
    Measure.map S.homeomorph (volume : Measure (Point n)) = S.density • volume := by
  let h : Point n → Point n := fun x => S.scale • x
  let g : Point n → Point n := fun x => x + S.translation
  have hh : Measurable h := measurable_const_smul _
  have hg : Measurable g := measurable_id.add_const _
  change Measure.map (g ∘ h ∘ S.orthogonal) volume = _
  rw [← Measure.map_map hg (hh.comp S.orthogonal.continuous.measurable),
    ← Measure.map_map hh S.orthogonal.continuous.measurable, S.orthogonal.measurePreserving.map_eq]
  change Measure.map g (Measure.map (S.scale • ·) volume) = _
  rw [Measure.map_addHaar_smul volume S.scale_pos.ne', Measure.map_smul _ hg.aemeasurable,
    (measurePreserving_add_right volume S.translation).map_eq]
  have hd : Module.finrank ℝ (Point n) = n := by simp [Point]
  simp only [hd, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg S.scale_pos.le _)), density]

theorem map_restrict_volume (S : Similarity n) (Ω : Opens (Point n)) :
    Measure.map S.homeomorph (volume.restrict (Ω : Set (Point n))) =
      S.density • volume.restrict (S.imageDomain Ω : Set (Point n)) := by
  ext A hA
  rw [Measure.map_apply S.homeomorph.continuous.measurable hA,
    Measure.restrict_apply (S.homeomorph.continuous.measurable hA), Measure.smul_apply,
    Measure.restrict_apply hA, ← Measure.smul_apply,
    ← S.map_volume, Measure.map_apply S.homeomorph.continuous.measurable
      (hA.inter (S.imageDomain Ω).isOpen.measurableSet), preimage_inter, S.preimage_imageDomain]

theorem volume_imageDomain (S : Similarity n) (Ω : Opens (Point n)) :
    volume (S.imageDomain Ω : Set (Point n)) =
      ENNReal.ofReal (S.scale ^ n) * volume (Ω : Set (Point n)) := by
  have he := congrArg (fun μ : Measure (Point n) => μ Set.univ) (S.map_restrict_volume Ω)
  rw [Measure.map_apply S.homeomorph.continuous.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Measure.smul_apply, Measure.restrict_apply_univ] at he
  rw [he, smul_eq_mul, ← mul_assoc, density, ← ENNReal.ofReal_mul (pow_nonneg S.scale_pos.le _),
    mul_inv_cancel₀ (pow_ne_zero _ S.scale_pos.ne'), ENNReal.ofReal_one, one_mul]

theorem measureReal_imageDomain (S : Similarity n) (Ω : Opens (Point n)) :
    volume.real (S.imageDomain Ω : Set (Point n)) = S.scale ^ n * volume.real (Ω : Set (Point n)) := by
  rw [measureReal_def, S.volume_imageDomain, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg S.scale_pos.le _), measureReal_def]

theorem integral_pullback (S : Similarity n) (Ω : Opens (Point n)) (f : Point n → ℝ) :
    (∫ x in (Ω : Set (Point n)), f (S.homeomorph x)) =
      (S.scale ^ n)⁻¹ * ∫ y in (S.imageDomain Ω : Set (Point n)), f y := by
  have h := S.homeomorph.toMeasurableEquiv.measurableEmbedding.integral_map
    (μ := volume.restrict (Ω : Set (Point n))) f
  change (∫ y, f y ∂Measure.map S.homeomorph (volume.restrict (Ω : Set (Point n)))) =
    (∫ x in (Ω : Set (Point n)), f (S.homeomorph x)) at h
  rw [← h, S.map_restrict_volume, integral_smul_measure, density,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg S.scale_pos.le _)), smul_eq_mul]

end Similarity
end NeumannProduct
