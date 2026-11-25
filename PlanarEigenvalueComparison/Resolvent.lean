module

public import PlanarEigenvalueComparison.CompactForm
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.Ring

/-! # The nonresonant and reduced form resolvents -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The resolvent from the mass space to the form space at an invertible shift. -/
def gramResolvent (j : V →L[ℂ] H) (c : ℂ) : H →L[ℂ] V :=
  (Ring.inverse (shiftedGram j c)).comp j.adjoint

theorem shiftedGram_gramResolvent_apply {j : V →L[ℂ] H} {c : ℂ} (h : IsUnit (shiftedGram j c))
    (f : H) : shiftedGram j c (gramResolvent j c f) = j.adjoint f :=
  DFunLike.congr_fun (Ring.mul_inverse_cancel (shiftedGram j c) h) (j.adjoint f)

/-- Inversion is analytic in the spectral parameter near an invertible shift. -/
theorem analyticAt_gramResolvent {j : V →L[ℂ] H} {c : ℂ} (h : IsUnit (shiftedGram j c)) :
    AnalyticAt ℂ (gramResolvent j) c := by
  have hshift : AnalyticAt ℂ (shiftedGram j) c := by
    exact analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
  have hinv := analyticOnNhd_inverse (𝕜 := ℂ) (shiftedGram j c) h
  let post : (V →L[ℂ] V) →L[ℂ] (H →L[ℂ] V) :=
    (ContinuousLinearMap.compL ℂ H V V).flip j.adjoint
  exact (post.analyticAt _).comp (hinv.comp hshift)

/-- The eigenspace resonant with the shift `c`. -/
def resonantEigenspace (j : V →L[ℂ] H) (c : ℂ) : Submodule ℂ V :=
  Module.End.eigenspace (gramOperator j).toLinearMap c⁻¹

instance (j : V →L[ℂ] H) (c : ℂ) : CompleteSpace (resonantEigenspace j c) := by
  have h : (resonantEigenspace j c : Set V) = {u | gramOperator j u = c⁻¹ • u} :=
    Set.ext fun _ => Module.End.mem_eigenspace_iff
  have hclosed : IsClosed (resonantEigenspace j c : Set V) := by
    rw [h]
    exact isClosed_eq (gramOperator j).continuous (continuous_const.smul continuous_id)
  exact hclosed.completeSpace_coe

/-- The orthogonal complement of the eigenspace resonant with the shift `c`. -/
def reducedFormDomain (j : V →L[ℂ] H) (c : ℂ) : Submodule ℂ V :=
  (resonantEigenspace j c)ᗮ

instance (j : V →L[ℂ] H) (c : ℂ) : CompleteSpace (reducedFormDomain j c) :=
  inferInstanceAs (CompleteSpace (resonantEigenspace j c)ᗮ)

/-- The form-domain inclusion restricted to the reduced space. -/
def reducedInclusion (j : V →L[ℂ] H) (c : ℂ) : reducedFormDomain j c →L[ℂ] H :=
  j.domRestrict (reducedFormDomain j c)

private theorem gramOperator_reduced_apply (j : V →L[ℂ] H) (c : ℂ) (u : reducedFormDomain j c) :
    (gramOperator (reducedInclusion j c) u : V) = gramOperator j (u : V) := by
  let T := gramOperator j
  have hsymm : T.toLinearMap.IsSymmetric := gramOperator_isSymmetric j
  have hu : T (u : V) ∈ reducedFormDomain j c :=
    hsymm.invariant_orthogonalComplement_eigenspace c⁻¹ u u.property
  let v : reducedFormDomain j c := ⟨T (u : V), hu⟩
  have hv : gramOperator (reducedInclusion j c) u = v := by
    apply ext_inner_left ℂ
    intro w
    rw [inner_gramOperator]
    change ⟪j (w : V), j (u : V)⟫_ℂ = ⟪(w : V), T (u : V)⟫_ℂ
    exact (inner_gramOperator _ _).symm
  exact congrArg Subtype.val hv

/-- The resonance disappears on the reduced form domain. -/
theorem isUnit_reducedShiftedGram {j : V →L[ℂ] H} (hj : IsCompactOperator j)
    {c : ℂ} (hc : c ≠ 0) : IsUnit (shiftedGram (reducedInclusion j c) c) := by
  have hcompact : IsCompactOperator (reducedInclusion j c) :=
    hj.comp_clm (reducedFormDomain j c).subtypeL
  apply isUnit_shiftedGram_of_trivial_kernel hcompact
  intro u hu
  have hshift : u - c • gramOperator (reducedInclusion j c) u = 0 := hu
  have hshift₀ : (u : V) - c • gramOperator j (u : V) = 0 := by
    have h := congrArg Subtype.val hshift
    change (u : V) - c • (gramOperator (reducedInclusion j c) u : V) = 0 at h
    rwa [gramOperator_reduced_apply] at h
  have heq := congrArg (fun w : V => c⁻¹ • w) (sub_eq_zero.mp hshift₀)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at heq
  have hE : (u : V) ∈ Module.End.eigenspace (gramOperator j).toLinearMap c⁻¹ :=
    Module.End.mem_eigenspace_iff.mpr heq.symm
  exact Subtype.ext (inner_self_eq_zero.mp (u.property _ hE))

/-- The reduced resolvent is analytic at the original resonance. -/
theorem analyticAt_reducedGramResolvent {j : V →L[ℂ] H} (hj : IsCompactOperator j)
    {c : ℂ} (hc : c ≠ 0) : AnalyticAt ℂ (gramResolvent (reducedInclusion j c)) c :=
  analyticAt_gramResolvent (isUnit_reducedShiftedGram hj hc)

/-- The singular coefficient before the scalar factor is the form-orthogonal
projection of `j†` onto the resonant eigenspace. -/
def resonantMassProjection (j : V →L[ℂ] H) (c : ℂ) : H →L[ℂ] V :=
  (resonantEigenspace j c).starProjection.comp j.adjoint

/-- The regular part of the form resolvent, lifted back to the full form domain. -/
def regularGramResolvent (j : V →L[ℂ] H) (c z : ℂ) : H →L[ℂ] V :=
  (reducedFormDomain j c).subtypeL.comp (gramResolvent (reducedInclusion j c) z)

theorem analyticAt_regularGramResolvent {j : V →L[ℂ] H} (hj : IsCompactOperator j) {c : ℂ}
    (hc : c ≠ 0) : AnalyticAt ℂ (regularGramResolvent j c) c := by
  let post := ContinuousLinearMap.compL ℂ H (reducedFormDomain j c) V (reducedFormDomain j c).subtypeL
  exact (post.analyticAt _).comp (analyticAt_reducedGramResolvent hj hc)

private theorem adjoint_reducedInclusion_apply (j : V →L[ℂ] H) (c : ℂ) (f : H) :
    ((reducedInclusion j c).adjoint f : V) = (reducedFormDomain j c).starProjection (j.adjoint f) := by
  let Y := reducedFormDomain j c
  have h : (reducedInclusion j c).adjoint f = Y.orthogonalProjectionOnto (j.adjoint f) := by
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact (j.adjoint_inner_right (y : V) f).symm
  exact congrArg Subtype.val h

theorem shiftedGram_reduced_apply (j : V →L[ℂ] H) (c z : ℂ) (u : reducedFormDomain j c) :
    (shiftedGram (reducedInclusion j c) z u : V) = shiftedGram j z (u : V) := by
  change (u : V) - z • (gramOperator (reducedInclusion j c) u : V) = (u : V) - z • gramOperator j u
  rw [gramOperator_reduced_apply]

set_option maxHeartbeats 850000 in
/-- The form resolvent splits into a simple scalar pole on the resonant
eigenspace and the resolvent on its orthogonal complement. -/
theorem gramResolvent_eq_singular_add_regular (j : V →L[ℂ] H) {c z : ℂ}
    (hz : IsUnit (shiftedGram j z)) (hzred : IsUnit (shiftedGram (reducedInclusion j c) z))
    (hscalar : 1 - z * c⁻¹ ≠ 0) :
    gramResolvent j z = (1 - z * c⁻¹)⁻¹ • resonantMassProjection j c + regularGramResolvent j c z := by
  ext f : 1
  have hInv (u : V) : Ring.inverse (shiftedGram j z) (shiftedGram j z u) = u :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel (shiftedGram j z) hz) u
  apply (Function.LeftInverse.injective hInv)
  rw [shiftedGram_gramResolvent_apply hz]
  change j.adjoint f = shiftedGram j z ((1 - z * c⁻¹)⁻¹ • resonantMassProjection j c f +
    (gramResolvent (reducedInclusion j c) z f : V))
  let E := resonantEigenspace j c
  have he : gramOperator j (resonantMassProjection j c f) = c⁻¹ • resonantMassProjection j c f :=
    Module.End.mem_eigenspace_iff.mp (E.orthogonalProjectionOnto (j.adjoint f)).property
  have hE : shiftedGram j z (resonantMassProjection j c f) = (1 - z * c⁻¹) • resonantMassProjection j c f := by
    change resonantMassProjection j c f - z • gramOperator j (resonantMassProjection j c f) = _
    rw [he, smul_smul, sub_smul, one_smul]
  rw [map_add, map_smul, hE, smul_smul, inv_mul_cancel₀ hscalar, one_smul, ← shiftedGram_reduced_apply,
    shiftedGram_gramResolvent_apply hzred, adjoint_reducedInclusion_apply]
  exact (E.starProjection_add_starProjection_orthogonal (j.adjoint f)).symm

/-- After scaling by the resonant parameter, the singular coefficient lifts
the mass-space orthogonal projection onto the image of the resonant eigenspace. -/
theorem scaled_resonantMassProjection_characterization (j : V →L[ℂ] H) {c : ℂ} (hc : c ≠ 0) (f : H) :
    let S := (resonantEigenspace j c).map j.toLinearMap
    let y := c • j (resonantMassProjection j c f)
    y ∈ S ∧ f - y ∈ Sᗮ := by
  let E := resonantEigenspace j c
  let p := E.orthogonalProjectionOnto (j.adjoint f)
  change c • j (p : V) ∈ E.map j.toLinearMap ∧ (f - c • j (p : V)) ∈ (E.map j.toLinearMap)ᗮ
  refine ⟨Submodule.smul_mem _ _ (Submodule.mem_map_of_mem p.property), ?_⟩
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
  have hep : gramOperator j (p : V) = c⁻¹ • (p : V) := Module.End.mem_eigenspace_iff.mp p.property
  have hpair : ⟪j v, c • j (p : V)⟫_ℂ = ⟪j v, f⟫_ℂ := by
    calc
      _ = c * ⟪v, gramOperator j (p : V)⟫_ℂ := by rw [inner_smul_right, inner_gramOperator]
      _ = ⟪v, (p : V)⟫_ℂ := by
        rw [hep, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      _ = ⟪v, j.adjoint f⟫_ℂ :=
        E.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨v, hv⟩ (j.adjoint f)
      _ = _ := j.adjoint_inner_right v f
  change ⟪j v, f - c • j (p : V)⟫_ℂ = 0
  rw [inner_sub_right, hpair, sub_self]

/-- The Laurent formula for the weak form resolvent. The numerator of the
simple pole is the lifted projection in `scaled_resonantMassProjection_characterization`. -/
theorem gramResolvent_laurent (j : V →L[ℂ] H) {c z : ℂ} (hc : c ≠ 0) (hn : z ≠ c)
    (hz : IsUnit (shiftedGram j z)) (hzred : IsUnit (shiftedGram (reducedInclusion j c) z)) :
    gramResolvent j z = -(z - c)⁻¹ • (c • resonantMassProjection j c) + regularGramResolvent j c z := by
  have hden : 1 - z * c⁻¹ = (c - z) * c⁻¹ := by rw [sub_mul, mul_inv_cancel₀ hc]
  have hnz : 1 - z * c⁻¹ ≠ 0 := by
    rw [hden]
    exact mul_ne_zero (sub_ne_zero.mpr hn.symm) (inv_ne_zero hc)
  rw [gramResolvent_eq_singular_add_regular j hz hzred hnz, hden, smul_smul, mul_inv_rev, inv_inv,
    ← neg_sub z c, inv_neg, mul_comm c]

/-- The weak Dirichlet resolvent with values in the form domain. -/
def dirichletFormResolvent (Ω : TopologicalSpace.Opens Point) (s : ℝ) : L2 Ω →L[ℂ] H10 Ω :=
  letI : InnerProductSpace ℂ (H1 Ω) := Submodule.innerProductSpace (H1 Ω)
  letI : InnerProductSpace ℂ (H10 Ω) := Submodule.innerProductSpace (H10 Ω)
  gramResolvent (V := H10 Ω) (H := L2 Ω) (formInclusion (H10 Ω)) ((s : ℂ) + 1)

/-- The weak Dirichlet resolvent, read as a map between `L²` spaces. -/
def dirichletResolventOnValues (Ω : TopologicalSpace.Opens Point) (s : ℝ) : L2 Ω →L[ℂ] L2 Ω :=
  (formInclusion (H10 Ω)).comp (dirichletFormResolvent Ω s)

end PlanarEigenvalueComparison
