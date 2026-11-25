module

public import PlanarEigenvalueComparison.SimilarityJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Invertible similarity transport of the zero-trace Sobolev space -/

public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace

namespace PlanarEigenvalueComparison

variable (S : NeumannProduct.Similarity 2) (Ω : Opens Point)

/-- The inverse similarity, used to transport both Sobolev spaces back. -/
def similarityInverse : NeumannProduct.Similarity 2 where
  orthogonal := S.orthogonal.symm
  scale := S.scale⁻¹
  scale_pos := inv_pos.mpr S.scale_pos
  translation := -(S.scale⁻¹ • S.orthogonal.symm S.translation)

@[simp] theorem similarityInverse_homeomorph : (similarityInverse S).homeomorph = S.homeomorph.symm := by
  apply Homeomorph.ext
  intro x
  rw [NeumannProduct.Similarity.homeomorph_apply, NeumannProduct.Similarity.homeomorph_symm_apply]
  change S.scale⁻¹ • S.orthogonal.symm x + -(S.scale⁻¹ • S.orthogonal.symm S.translation) =
    S.scale⁻¹ • S.orthogonal.symm (x - S.translation)
  rw [map_sub, smul_sub, sub_eq_add_neg]

@[simp] theorem similarityInverse_imageDomain : (similarityInverse S).imageDomain (S.imageDomain Ω) = Ω := by
  apply SetLike.coe_injective
  change (similarityInverse S).homeomorph '' (S.homeomorph '' (Ω : Set Point)) = Ω
  rw [similarityInverse_homeomorph, ← image_comp]
  simp only [Homeomorph.symm_comp_self, image_id]

private def similarityPushTestFrom {V : Opens Point} (h : S.imageDomain Ω = V) (φ : 𝓓(Ω, ℂ)) : 𝓓(V, ℂ) :=
  h ▸ similarityPushTest S Ω φ

private theorem similarityPullbackL2_value_from {V : Opens Point} (h : S.imageDomain Ω = V) (u : H1 V) :
    H1.value Ω (similarityPullbackH1 S Ω (h.symm ▸ u)) =ᵐ[volume.restrict (Ω : Set Point)]
      fun x => H1.value V u (S.homeomorph x) := by
  subst V
  rw [value_similarityPullbackH1]
  exact similarityPullbackL2_ae S Ω _

theorem similarityPullbackH1_inverse_apply (u : H1 Ω) :
    similarityPullbackH1 S Ω (similarityPullbackH1 (similarityInverse S) (S.imageDomain Ω)
      ((similarityInverse_imageDomain S Ω).symm ▸ u)) = u := by
  let w := similarityPullbackH1 (similarityInverse S) (S.imageDomain Ω)
    ((similarityInverse_imageDomain S Ω).symm ▸ u)
  apply H1.value_injective Ω
  rw [value_similarityPullbackH1]
  apply Lp.ext
  filter_upwards [similarityPullbackL2_ae S Ω (H1.value (S.imageDomain Ω) w),
    ae_similarity_pullback S Ω (similarityPullbackL2_value_from (similarityInverse S) (S.imageDomain Ω)
      (similarityInverse_imageDomain S Ω) u)] with x hx hy
  rw [hx, show H1.value (S.imageDomain Ω) w (S.homeomorph x) = _ from hy,
    similarityInverse_homeomorph, Homeomorph.symm_apply_apply]

theorem similarityPullbackH1_surjective : Function.Surjective (similarityPullbackH1 S Ω) := fun u =>
  ⟨_, similarityPullbackH1_inverse_apply S Ω u⟩

private theorem similarityPullbackH1_ofTest (φ : 𝓓(S.imageDomain Ω, ℂ)) :
    similarityPullbackH1 S Ω (H1.ofTest φ) = H1.ofTest (similarityPushTestFrom (similarityInverse S)
      (S.imageDomain Ω) (similarityInverse_imageDomain S Ω) φ) := by
  let ψ := similarityPushTestFrom (similarityInverse S) (S.imageDomain Ω) (similarityInverse_imageDomain S Ω) φ
  have hψ (x : Point) : ψ x = φ (S.homeomorph x) := by
    have h (T : NeumannProduct.Similarity 2) {U V : Opens Point} (h : T.imageDomain U = V)
        (φ' : 𝓓(U, ℂ)) : (similarityPushTestFrom T U h φ' : Point → ℂ) = φ' ∘ T.homeomorph.symm := by
      subst V
      exact coe_similarityPushTest T U φ'
    rw [show (ψ : Point → ℂ) = _ from h _ (similarityInverse_imageDomain S Ω) φ,
      Function.comp_apply, similarityInverse_homeomorph, Homeomorph.symm_symm]
  apply H1.value_injective Ω
  rw [value_similarityPullbackH1, H1.value_ofTest, H1.value_ofTest]
  apply Lp.ext
  filter_upwards [similarityPullbackL2_ae S Ω ((test_memLp φ).toLp _),
    ae_similarity_pullback S Ω (test_memLp φ).coeFn_toLp, (test_memLp ψ).coeFn_toLp] with x hx hy hz
  rw [hx, hy, hz, hψ]

private theorem map_mem_of_mem_closure_span {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (P : E →L[ℂ] F) (Q : Submodule ℂ F)
    (hQ : IsClosed (Q : Set F)) (T : Set E) (hT : ∀ x ∈ T, P x ∈ Q)
    {u : E} (hu : u ∈ (Submodule.span ℂ T).topologicalClosure) : P u ∈ Q := by
  let X := Q.comap P.toLinearMap
  have hX : IsClosed (X : Set E) := hQ.preimage P.continuous
  have hspan : Submodule.span ℂ T ≤ X := Submodule.span_le.mpr hT
  exact Submodule.topologicalClosure_minimal _ hspan hX hu

set_option maxHeartbeats 1200000 in
theorem similarityPullbackH1_mem_H10 {u : H1 (S.imageDomain Ω)} (hu : u ∈ H10 (S.imageDomain Ω)) :
    similarityPullbackH1 S Ω u ∈ H10 Ω := by
  have hclosed : IsClosed (H10 Ω : Set (H1 Ω)) := Submodule.isClosed_topologicalClosure _
  refine map_mem_of_mem_closure_span (similarityPullbackH1 S Ω) (H10 Ω) hclosed
    (range (H1.ofTest (Ω := S.imageDomain Ω))) ?_ hu
  rintro _ ⟨φ, rfl⟩
  rw [similarityPullbackH1_ofTest]
  exact H1.ofTest_mem_H10 _

private theorem cast_mem_H10 {U V : Opens Point} (e : U = V) {u : H1 V} (hu : u ∈ H10 V) :
    (e.symm ▸ u : H1 U) ∈ H10 U := by
  subst V
  exact hu

theorem similarityPullbackH1_mem_H10_iff {u : H1 (S.imageDomain Ω)} :
    similarityPullbackH1 S Ω u ∈ H10 Ω ↔ u ∈ H10 (S.imageDomain Ω) := by
  refine ⟨fun hu => ?_, similarityPullbackH1_mem_H10 S Ω⟩
  let f := similarityPullbackH1 S Ω u
  let w := similarityPullbackH1 (similarityInverse S) (S.imageDomain Ω)
    ((similarityInverse_imageDomain S Ω).symm ▸ f)
  have hw : w ∈ H10 (S.imageDomain Ω) := by
    apply similarityPullbackH1_mem_H10
    exact cast_mem_H10 (similarityInverse_imageDomain S Ω) hu
  have he : w = u := similarityPullbackH1_injective S Ω (similarityPullbackH1_inverse_apply S Ω f)
  exact he ▸ hw

end PlanarEigenvalueComparison
