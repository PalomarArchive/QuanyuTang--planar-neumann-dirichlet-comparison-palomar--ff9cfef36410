module

public import PlanarEigenvalueComparison.SpectralSimilarity
public import PlanarEigenvalueComparison.ThresholdCone
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Aligning the seed frequency and transporting its trace condition -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Topology

namespace PlanarEigenvalueComparison

private theorem exterior_homeomorph_image (e : Point ≃ₜ Point) (U : Set Point) :
    e '' exterior U = exterior (e '' U) := by
  rw [exterior, exterior]
  calc
    e '' (closure U)ᶜ = (e '' closure U)ᶜ := e.toEquiv.image_compl _
    _ = (closure (e '' U))ᶜ := congrArg (fun A : Set Point => Aᶜ) (e.image_closure U)

private theorem image_exteriorComponent (e : Point ≃ₜ Point) {U C : Set Point}
    (hC : C ∈ exteriorComponents U) : e '' C ∈ exteriorComponents (e '' U) := by
  obtain ⟨x, hx, rfl⟩ := hC
  change ∃ y ∈ exterior (e '' U), e '' connectedComponentIn (exterior U) x = connectedComponentIn (exterior (e '' U)) y
  rw [← exterior_homeomorph_image]
  exact ⟨e x, mem_image_of_mem _ hx, e.image_connectedComponentIn hx⟩

/-- The bijection of exterior components induced by a plane similarity. -/
def similarityExteriorComponents (S : NeumannProduct.Similarity 2) (Ω : Opens Point) :
    exteriorComponents (Ω : Set Point) ≃ exteriorComponents (S.imageDomain Ω : Set Point) where
  toFun C := ⟨S.homeomorph '' (C : Set Point), image_exteriorComponent S.homeomorph C.property⟩
  invFun C := ⟨S.homeomorph.symm '' (C : Set Point), by
    have h := image_exteriorComponent S.homeomorph.symm C.property
    change _ ∈ exteriorComponents (S.homeomorph.symm '' (S.homeomorph '' (Ω : Set Point))) at h
    rwa [← image_comp, Homeomorph.symm_comp_self, image_id] at h⟩
  left_inv C := by
    apply Subtype.ext
    change S.homeomorph.symm '' (S.homeomorph '' (C : Set Point)) = (C : Set Point)
    rw [← image_comp, Homeomorph.symm_comp_self, image_id]
  right_inv C := by
    apply Subtype.ext
    change S.homeomorph '' (S.homeomorph.symm '' (C : Set Point)) = (C : Set Point)
    rw [← image_comp, Homeomorph.self_comp_symm, image_id]

theorem isBounded_similarityExteriorComponents_iff (S : NeumannProduct.Similarity 2) (Ω : Opens Point)
    (C : exteriorComponents (Ω : Set Point)) :
    Bornology.IsBounded (similarityExteriorComponents S Ω C : Set Point) ↔ Bornology.IsBounded (C : Set Point) := by
  constructor
  · intro h
    have he := (similarityInverse S).lipschitzWith_homeomorph.isBounded_image h
    change Bornology.IsBounded ((similarityInverse S).homeomorph '' (S.homeomorph '' (C : Set Point))) at he
    rwa [similarityInverse_homeomorph, ← image_comp, Homeomorph.symm_comp_self, image_id] at he
  · exact S.lipschitzWith_homeomorph.isBounded_image

private theorem contDiff_similarity_symm (S : NeumannProduct.Similarity 2) :
    ContDiff ℝ (⊤ : ℕ∞) (S.homeomorph.symm : Point → Point) := by
  rw [show (S.homeomorph.symm : Point → Point) =
      fun x => S.scale⁻¹ • S.orthogonal.symm (x - S.translation) from funext S.homeomorph_symm_apply]
  exact (S.orthogonal.symm.toContinuousLinearEquiv.contDiff.comp (contDiff_id.sub contDiff_const)).const_smul _

set_option maxHeartbeats 2600000 in
/-- Transport all component cutoffs, including the zero regions used for
the weak outer trace condition. -/
def similarityComponentCutoffs (S : NeumannProduct.Similarity 2) (Ω : Opens Point)
    (χ : ComponentCutoffs (Ω : Set Point)) : ComponentCutoffs (S.imageDomain Ω : Set Point) := by
  let e := S.homeomorph
  let E := similarityExteriorComponents S Ω
  refine ⟨fun C => χ.cutoff (E.symm C) ∘ e.symm,
    fun C => (χ.smooth _).comp (contDiff_similarity_symm S), fun C => (χ.compact _).comp_homeomorph e.symm,
      ?_, ?_, ?_⟩
  · intro C p hp
    have he : e '' (E.symm C : Set Point) = (C : Set Point) := congrArg Subtype.val (E.apply_symm_apply C)
    have hp' : e.symm p ∈ frontier (E.symm C : Set Point) := by
      rw [← he, ← e.image_frontier] at hp
      exact (e.injective.mem_set_image).mp (by simpa using hp)
    exact (χ.near_frontier _ _ hp').comp_tendsto e.symm.continuous.continuousAt
  · intro C hC p hp
    have he : e '' (E.symm C : Set Point) = (C : Set Point) := congrArg Subtype.val (E.apply_symm_apply C)
    have hcb : Bornology.IsBounded (E.symm C : Set Point) := by
      apply (isBounded_similarityExteriorComponents_iff S Ω (E.symm C)).mp
      change Bornology.IsBounded (E (E.symm C) : Set Point)
      rw [E.apply_symm_apply]
      exact hC
    have hp' : e.symm p ∈ (E.symm C : Set Point) := by
      rw [← he] at hp
      exact (e.injective.mem_set_image).mp (by simpa using hp)
    exact χ.inside_bounded _ hcb _ hp'
  · intro C D hDC
    apply Set.disjoint_left.mpr
    intro p hp hD
    have hts : e.symm p ∈ tsupport (χ.cutoff (E.symm C)) :=
      tsupport_comp_subset_preimage _ e.symm.continuous hp
    have he : e '' (E.symm D : Set Point) = (D : Set Point) := congrArg Subtype.val (E.apply_symm_apply D)
    have hp' : e.symm p ∈ closure (E.symm D : Set Point) := by
      rw [← he, ← e.image_closure] at hD
      exact (e.injective.mem_set_image).mp (by simpa using hD)
    exact Set.disjoint_left.mp (χ.disjoint_support _ _ (fun h => hDC (E.symm.injective h))) hts hp'

theorem similarityComponentCutoffs_apply_image (S : NeumannProduct.Similarity 2) (Ω : Opens Point)
    (χ : ComponentCutoffs (Ω : Set Point)) (C : exteriorComponents (Ω : Set Point)) (x : Point) :
    (similarityComponentCutoffs S Ω χ).cutoff (similarityExteriorComponents S Ω C) (S.homeomorph x) = χ.cutoff C x := by
  unfold similarityComponentCutoffs
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Homeomorph.symm_apply_apply]

set_option maxHeartbeats 1650000 in
theorem cutComponent_similarityPullbackH1 (S : NeumannProduct.Similarity 2) (Ω : Opens Point)
    (χ : ComponentCutoffs (Ω : Set Point)) (C : exteriorComponents (Ω : Set Point)) (u : H1 (S.imageDomain Ω)) :
    cutComponent χ C (similarityPullbackH1 S Ω u) = similarityPullbackH1 S Ω
      (cutComponent (similarityComponentCutoffs S Ω χ) (similarityExteriorComponents S Ω C) u) := by
  let v := similarityPullbackH1 S Ω u
  let χ' := similarityComponentCutoffs S Ω χ
  let C' := similarityExteriorComponents S Ω C
  let w := cutComponent χ' C' u
  apply H1.value_injective Ω
  rw [value_similarityPullbackH1]
  apply Lp.ext
  filter_upwards [value_cutComponent_ae χ C v, similarityPullbackL2_ae S Ω (H1.value (S.imageDomain Ω) u),
    similarityPullbackL2_ae S Ω (H1.value (S.imageDomain Ω) w),
    ae_similarity_pullback S Ω (value_cutComponent_ae χ' C' u)] with x hx hv hw hu
  have hv' : H1.value Ω v x = H1.value (S.imageDomain Ω) u (S.homeomorph x) := by
    change H1.value Ω (similarityPullbackH1 S Ω u) x = _
    rw [value_similarityPullbackH1]
    exact hv
  change H1.value Ω (cutComponent χ C v) x = similarityPullbackL2 S Ω (H1.value (S.imageDomain Ω) w) x
  rw [hx, hv', hw, show H1.value (S.imageDomain Ω) w (S.homeomorph x) = _ from hu,
    show χ'.cutoff C' (S.homeomorph x) = χ.cutoff C x from similarityComponentCutoffs_apply_image S Ω χ C x]

theorem planeWaveH1_similarityPullbackH1_of_isometry (S : NeumannProduct.Similarity 2) (Ω : Opens Point)
    (hscale : S.scale = 1) (htr : S.translation = 0) (hΩ : IsAdmissible Ω) (K : Point) :
    similarityPullbackH1 S Ω (planeWaveH1 (admissible_similarity_image S Ω hΩ).2.2.1 (S.orthogonal K)) =
      planeWaveH1 hΩ.2.2.1 K := by
  let hb := (admissible_similarity_image S Ω hΩ).2.2.1
  apply H1.value_injective Ω
  rw [value_similarityPullbackH1]
  apply Lp.ext
  filter_upwards [similarityPullbackL2_ae S Ω (H1.value (S.imageDomain Ω) (planeWaveH1 hb (S.orthogonal K))),
    ae_similarity_pullback S Ω (value_planeWaveH1_ae hb (S.orthogonal K)), value_planeWaveH1_ae hΩ.2.2.1 K]
    with x hx hy hz
  rw [hx, hy, hz, planeWave, planeWave, NeumannProduct.Similarity.homeomorph_apply, hscale, htr, one_smul, add_zero,
    S.orthogonal.inner_map_map]

set_option maxHeartbeats 2350000 in
theorem thresholdSeed_similarity (S : NeumannProduct.Similarity 2) (Ω : Opens Point)
    (hscale : S.scale = 1) (htr : S.translation = 0) (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point))
    (outer : exteriorComponents (Ω : Set Point)) {s : ℝ} (seed : ThresholdSeed hΩ χ outer s) :
    ∃ seed' : ThresholdSeed (admissible_similarity_image S Ω hΩ) (similarityComponentCutoffs S Ω χ)
      (similarityExteriorComponents S Ω outer) s, seed'.K = S.orthogonal seed.K := by
  let Ω' := S.imageDomain Ω
  let hΩ' := admissible_similarity_image S Ω hΩ
  let χ' := similarityComponentCutoffs S Ω χ
  let outer' := similarityExteriorComponents S Ω outer
  let P := similarityPullbackH1 S Ω
  let a := planeWaveH1 hΩ'.2.2.1 (S.orthogonal seed.K)
  refine ⟨⟨S.orthogonal seed.K, by rw [LinearIsometryEquiv.norm_map, seed.onSphere], ?_⟩, rfl⟩
  rintro ⟨u, hu, he⟩
  have hZ : cutComponent χ' outer' (u - a) ∈ H10 Ω' := by
    apply (componentTrace_eq_zero_iff χ' outer' _).mp
    rw [map_sub, sub_eq_zero]
    exact he
  have hPu : P u ∈ neumannEigenspace Ω s := by
    have h := (mem_neumannEigenspace_similarityPullbackH1 S Ω).mpr hu
    simpa [hscale] using h
  have hzero := similarityPullbackH1_mem_H10 S Ω hZ
  rw [← cutComponent_similarityPullbackH1 S Ω χ outer, map_sub, planeWaveH1_similarityPullbackH1_of_isometry S Ω hscale htr hΩ] at hzero
  have hh := (componentTrace_eq_zero_iff χ outer _).mpr hzero
  rw [map_sub, sub_eq_zero] at hh
  exact seed.traceOutside ⟨P u, hPu, hh⟩

theorem exists_isometricSeedAlignment {K : Point} {κ : ℝ} (hκ : 0 < κ) (hK : ‖K‖ ^ 2 = κ ^ 2) :
    ∃ S : NeumannProduct.Similarity 2, S.scale = 1 ∧ S.translation = 0 ∧ S.orthogonal K = seedFrequency κ := by
  let P := seedFrequency κ
  have hp : ‖P‖ = κ := by simp [P, seedFrequency, PiLp.norm_single, Real.norm_of_nonneg hκ.le]
  have he : ‖K‖ = ‖P‖ := by
    rw [hp]
    exact (sq_eq_sq₀ (norm_nonneg _) hκ.le).mp hK
  let e := (ℝ ∙ (K - P))ᗮ.reflection
  exact ⟨⟨e, 1, zero_lt_one, 0⟩, rfl, rfl, Submodule.reflection_sub he⟩

end PlanarEigenvalueComparison
