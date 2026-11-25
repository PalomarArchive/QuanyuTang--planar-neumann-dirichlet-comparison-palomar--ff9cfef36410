module

public import PlanarEigenvalueComparison.SimilarityValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The weak gradient under a planar similarity -/

public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace

namespace PlanarEigenvalueComparison

variable (S : NeumannProduct.Similarity 2) (Ω : Opens Point)

/-- The `j`th component of the image of the `i`th coordinate vector. -/
@[expose]
def similarityCoordinate (i j : Fin 2) : ℝ := (S.orthogonal (EuclideanSpace.single i 1)) j

private theorem fderiv_coordinate_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point →L[ℝ] E) (v : Point) : T v = ∑ j : Fin 2, v j • T (EuclideanSpace.single j 1) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have h : ∑ j : Fin 2, v j • EuclideanSpace.single j (1 : ℝ) = v := by
    simpa only [e, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using e.sum_repr v
  calc
    T v = T (∑ j : Fin 2, v j • EuclideanSpace.single j (1 : ℝ)) := congrArg T h.symm
    _ = _ := by simp only [map_sum, map_smul]

theorem similarityPullbackL2_realTest (φ : 𝓓(Ω, ℝ)) :
    similarityPullbackL2 S Ω (realTestValue (similarityPushTest S Ω φ)) = realTestValue φ := by
  let ψ := similarityPushTest S Ω φ
  apply Lp.ext
  filter_upwards [similarityPullbackL2_ae S Ω (realTestValue ψ),
    ae_similarity_pullback S Ω (realTest_memLp ψ).coeFn_toLp, (realTest_memLp φ).coeFn_toLp] with x hx hψ hφ
  rw [hx, show realTestValue ψ (S.homeomorph x) = _ from hψ, show realTestValue φ x = _ from hφ]
  exact congrArg Complex.ofReal (similarityPushTest_homeomorph S Ω φ x)

set_option maxHeartbeats 1900000 in
private theorem similarityPullbackL2_realTestPartial (φ : 𝓓(Ω, ℝ)) (i : Fin 2) :
    realTestValue (testPartial i φ) = (S.scale : ℂ) • ∑ j : Fin 2,
      (similarityCoordinate S i j : ℂ) • similarityPullbackL2 S Ω (realTestValue (testPartial j (similarityPushTest S Ω φ))) := by
  let ψ := similarityPushTest S Ω φ
  let a (j : Fin 2) := similarityPullbackL2 S Ω (realTestValue (testPartial j ψ))
  let b (j : Fin 2) := (similarityCoordinate S i j : ℂ) • a j
  let t : L2 Ω := ∑ j, b j
  have hcap : ∀ᵐ x ∂volume.restrict (Ω : Set Point), ∀ j,
      a j x = (testPartial j ψ (S.homeomorph x) : ℂ) := by
    apply ae_all_iff.mpr
    intro j
    exact (similarityPullbackL2_ae S Ω (realTestValue (testPartial j ψ))).trans
      (ae_similarity_pullback S Ω (realTest_memLp (testPartial j ψ)).coeFn_toLp)
  have hb : ∀ᵐ x ∂volume.restrict (Ω : Set Point), ∀ j,
      b j x = (similarityCoordinate S i j : ℂ) * a j x := by
    apply ae_all_iff.mpr
    intro j
    exact (Lp.coeFn_smul (similarityCoordinate S i j : ℂ) (a j)).mono fun _ h => h
  apply Lp.ext
  change (realTestValue (testPartial i φ) : Point → ℂ) =ᵐ[_] ((S.scale : ℂ) • t : L2 Ω)
  filter_upwards [hcap, hb, (realTest_memLp (testPartial i φ)).coeFn_toLp, Lp.coeFn_smul (S.scale : ℂ) t,
    Lp.coeFn_finsetSum (s := Finset.univ) b] with x ha hb' hc hd he
  have hc' : realTestValue (testPartial i φ) x = (testPartial i φ x : ℂ) := hc
  rw [hc', hd, Pi.smul_apply, show t x = ∑ j, b j x from he, Finset.sum_congr rfl (fun j _ => hb' j),
    Finset.sum_congr rfl (fun j _ => congrArg (fun z : ℂ => (similarityCoordinate S i j : ℂ) * z) (ha j))]
  have h : testPartial i φ x = S.scale * ∑ j : Fin 2, similarityCoordinate S i j * testPartial j ψ (S.homeomorph x) := by
    have ht := fderiv_similarityPushTest S Ω φ x (EuclideanSpace.single i 1)
    change fderiv ℝ ψ (S.homeomorph x) (S.orthogonal (EuclideanSpace.single i 1)) = _ at ht
    rw [fderiv_coordinate_sum (fderiv ℝ ψ (S.homeomorph x)) (S.orthogonal (EuclideanSpace.single i 1))] at ht
    have hsum : (∑ j : Fin 2, similarityCoordinate S i j * testPartial j ψ (S.homeomorph x)) =
        S.scale⁻¹ * testPartial i φ x := by
      simpa only [similarityCoordinate, smul_eq_mul, ← testPartial_apply] using ht
    rw [hsum, ← mul_assoc, mul_inv_cancel₀ S.scale_pos.ne', one_mul]
  simpa only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum] using congrArg Complex.ofReal h

private def similarityPullbackGradientPoint (i : Fin 2) : GradientL2 (S.imageDomain Ω) →L[ℂ] L2 Ω :=
  (S.scale : ℂ) • ∑ j : Fin 2, (similarityCoordinate S i j : ℂ) •
    (similarityPullbackL2 S Ω).comp (PiLp.proj 2 (fun _ : Fin 2 => L2 (S.imageDomain Ω)) j)

private def similarityPullbackGradient : GradientL2 (S.imageDomain Ω) →L[ℂ] GradientL2 Ω :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => L2 Ω)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (similarityPullbackGradientPoint S Ω))

private theorem similarityPullbackGradient_apply (g : GradientL2 (S.imageDomain Ω)) (i : Fin 2) :
    similarityPullbackGradient S Ω g i = (S.scale : ℂ) • ∑ j : Fin 2,
      (similarityCoordinate S i j : ℂ) • similarityPullbackL2 S Ω (g j) := by
  change similarityPullbackGradientPoint S Ω i g = _
  simp only [similarityPullbackGradientPoint, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply]

set_option maxHeartbeats 1900000 in
private theorem isWeakGradient_similarity (v : H1 (S.imageDomain Ω)) :
    IsWeakGradient (similarityPullbackL2 S Ω (H1.value (S.imageDomain Ω) v))
      (similarityPullbackGradient S Ω (H1.gradient (S.imageDomain Ω) v)) := by
  intro i φ
  let ψ := similarityPushTest S Ω φ
  let P := similarityPullbackL2 S Ω
  let u := H1.value (S.imageDomain Ω) v
  let g := H1.gradient (S.imageDomain Ω) v
  have hp (j : Fin 2) : ⟪P (realTestValue (testPartial j ψ)), P u⟫_ℂ = -⟪P (realTestValue ψ), P (g j)⟫_ℂ := by
    have h : ⟪realTestValue (testPartial j ψ), u⟫_ℂ = -⟪realTestValue ψ, g j⟫_ℂ := v.property j ψ
    rw [inner_similarityPullbackL2, inner_similarityPullbackL2, h, smul_neg]
  rw [similarityPullbackL2_realTestPartial S Ω φ i, ← similarityPullbackL2_realTest S Ω φ,
    similarityPullbackGradient_apply]
  change ⟪(S.scale : ℂ) • ∑ j : Fin 2, (similarityCoordinate S i j : ℂ) • P (realTestValue (testPartial j ψ)), P u⟫_ℂ =
    -⟪P (realTestValue ψ), (S.scale : ℂ) • ∑ j : Fin 2, (similarityCoordinate S i j : ℂ) • P (g j)⟫_ℂ
  simp only [inner_smul_left, inner_smul_right, sum_inner, inner_sum, Complex.conj_ofReal, hp, mul_neg,
    Finset.sum_neg_distrib]

/-- Sobolev pullback. Its gradient is given by the weak chain rule. -/
def similarityPullbackH1 : H1 (S.imageDomain Ω) →L[ℂ] H1 Ω :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ (L2 Ω) (GradientL2 Ω)).symm.toContinuousLinearMap.comp
    (((similarityPullbackL2 S Ω).comp (H1.value (S.imageDomain Ω))).prod
      ((similarityPullbackGradient S Ω).comp (H1.gradient (S.imageDomain Ω))))).codRestrict (H1 Ω)
        (isWeakGradient_similarity S Ω)

private theorem value_similarityPullbackH1_aux (u : H1 (S.imageDomain Ω)) :
    H1.value Ω (similarityPullbackH1 S Ω u) = similarityPullbackL2 S Ω (H1.value (S.imageDomain Ω) u) := rfl

theorem value_similarityPullbackH1 (u : H1 (S.imageDomain Ω)) :
    H1.value Ω (similarityPullbackH1 S Ω u) = similarityPullbackL2 S Ω (H1.value (S.imageDomain Ω) u) :=
  value_similarityPullbackH1_aux S Ω u

theorem mass_similarityPullbackH1 (u v : H1 (S.imageDomain Ω)) :
    mass Ω (similarityPullbackH1 S Ω u) (similarityPullbackH1 S Ω v) =
      ((S.scale ^ 2)⁻¹ : ℝ) • mass (S.imageDomain Ω) u v := by
  simp only [mass_apply, value_similarityPullbackH1, inner_similarityPullbackL2]

theorem similarityPullbackH1_injective : Function.Injective (similarityPullbackH1 S Ω) := by
  intro u v h
  have h₀ : similarityPullbackH1 S Ω (u - v) = 0 := by rw [map_sub, h, sub_self]
  have h₁ := mass_similarityPullbackH1 S Ω (u - v) (u - v)
  rw [h₀, map_zero] at h₁
  have hm : mass (S.imageDomain Ω) (u - v) (u - v) = 0 :=
    (smul_eq_zero.mp h₁.symm).resolve_left (inv_ne_zero (pow_ne_zero _ S.scale_pos.ne'))
  have hv : H1.value (S.imageDomain Ω) (u - v) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    simpa only [mass_apply] using hm
  apply sub_eq_zero.mp
  apply H1.value_injective (S.imageDomain Ω)
  simpa using hv

theorem gradient_similarityPullbackH1 (u : H1 (S.imageDomain Ω)) (i : Fin 2) :
    H1.gradient Ω (similarityPullbackH1 S Ω u) i = (S.scale : ℂ) • ∑ j : Fin 2,
      (similarityCoordinate S i j : ℂ) • similarityPullbackL2 S Ω (H1.gradient (S.imageDomain Ω) u j) :=
  similarityPullbackGradient_apply S Ω _ i

end PlanarEigenvalueComparison
