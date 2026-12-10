module

public import PlanarEigenvalueComparison.Sobolev
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Extension by zero on nested open sets -/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω M : Opens Point} (hΩ : Ω ≤ M)

include hΩ in
theorem memLp_indicator_extension (u : L2 Ω) :
    MemLp ((Ω : Set Point).indicator (u : Point → ℂ)) 2 (volume.restrict (M : Set Point)) := by
  rw [memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet,
    Measure.restrict_restrict_of_subset hΩ]
  exact Lp.memLp u

/-- Extension by zero of a square-integrable function on a smaller open set. -/
def extendL2Value (u : L2 Ω) : L2 M := (memLp_indicator_extension hΩ u).toLp _

theorem extendL2Value_ae (u : L2 Ω) :
    extendL2Value hΩ u =ᵐ[volume.restrict (M : Set Point)] (Ω : Set Point).indicator (u : Point → ℂ) :=
  (memLp_indicator_extension hΩ u).coeFn_toLp

include hΩ in
private theorem eventually_on_small_set {p : Point → Prop}
    (hp : ∀ᵐ x ∂volume.restrict (Ω : Set Point), p x) :
    ∀ᵐ x ∂volume.restrict (M : Set Point), x ∈ (Ω : Set Point) → p x := by
  apply (ae_restrict_iff' Ω.isOpen.measurableSet).mp
  rw [Measure.restrict_restrict_of_subset hΩ]
  exact hp

theorem extendL2Value_add (u v : L2 Ω) : extendL2Value hΩ (u + v) = extendL2Value hΩ u + extendL2Value hΩ v := by
  apply Lp.ext
  filter_upwards [extendL2Value_ae hΩ (u + v), extendL2Value_ae hΩ u, extendL2Value_ae hΩ v,
    Lp.coeFn_add (extendL2Value hΩ u) (extendL2Value hΩ v), eventually_on_small_set hΩ (Lp.coeFn_add u v)]
      with x huv hu hv hsum hx
  rw [huv, hsum, Pi.add_apply, hu, hv]
  by_cases hm : x ∈ (Ω : Set Point)
  · simp only [indicator_of_mem hm]
    exact hx hm
  · simp [hm]

theorem extendL2Value_smul (c : ℂ) (u : L2 Ω) : extendL2Value hΩ (c • u) = c • extendL2Value hΩ u := by
  apply Lp.ext
  filter_upwards [extendL2Value_ae hΩ (c • u), extendL2Value_ae hΩ u,
    Lp.coeFn_smul c (extendL2Value hΩ u), eventually_on_small_set hΩ (Lp.coeFn_smul c u)]
      with x hcu hu hsmul hx
  rw [hcu, hsmul, Pi.smul_apply, hu]
  by_cases hm : x ∈ (Ω : Set Point)
  · simp only [indicator_of_mem hm]
    exact hx hm
  · simp [hm]

theorem norm_extendL2Value (u : L2 Ω) : ‖extendL2Value hΩ u‖ = ‖u‖ := by
  rw [extendL2Value, Lp.norm_toLp,
    eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet,
    Measure.restrict_restrict_of_subset hΩ, Lp.norm_def]

/-- Extension by zero is a complex linear isometry of the square-integrable spaces. -/
def extendL2 : L2 Ω →ₗᵢ[ℂ] L2 M where
  toFun := extendL2Value hΩ
  map_add' := extendL2Value_add hΩ
  map_smul' := extendL2Value_smul hΩ
  norm_map' := norm_extendL2Value hΩ

theorem extendL2_ae (u : L2 Ω) :
    extendL2 hΩ u =ᵐ[volume.restrict (M : Set Point)] (Ω : Set Point).indicator (u : Point → ℂ) :=
  extendL2Value_ae hΩ u

theorem extendL2_toLp_of_zero_off {f : Point → ℂ}
    (hsmall : MemLp f 2 (volume.restrict (Ω : Set Point)))
    (hlarge : MemLp f 2 (volume.restrict (M : Set Point)))
    (hzero : ∀ x ∉ (Ω : Set Point), f x = 0) :
    extendL2 hΩ (hsmall.toLp f) = hlarge.toLp f := by
  apply Lp.ext
  filter_upwards [extendL2Value_ae hΩ (hsmall.toLp f), hlarge.coeFn_toLp,
    eventually_on_small_set hΩ hsmall.coeFn_toLp] with x he hl hs
  change extendL2Value hΩ (hsmall.toLp f) x = hlarge.toLp f x
  rw [he, hl]
  by_cases hx : x ∈ (Ω : Set Point)
  · exact (indicator_of_mem hx _).trans (hs hx)
  · rw [indicator_of_notMem hx, hzero x hx]

private def extendGradient (hΩ : Ω ≤ M) : GradientL2 Ω →L[ℂ] GradientL2 M :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => L2 M)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 =>
      (extendL2 hΩ).toContinuousLinearMap.comp (PiLp.proj 2 (fun _ : Fin 2 => L2 Ω) i))

/-- Extend a candidate Sobolev function and gradient by zero componentwise. -/
def extendAmbient (hΩ : Ω ≤ M) : SobolevAmbient Ω →L[ℂ] SobolevAmbient M :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (L2 M) (GradientL2 M)).symm.toContinuousLinearMap.comp
    (((extendL2 hΩ).toContinuousLinearMap.comp (WithLp.fstL 2 ℂ (L2 Ω) (GradientL2 Ω))).prod
      ((extendGradient hΩ).comp (WithLp.sndL 2 ℂ (L2 Ω) (GradientL2 Ω))))

private theorem extendAmbient_fst_aux (w : SobolevAmbient Ω) :
    (extendAmbient hΩ w).fst = extendL2 hΩ w.fst := rfl

private theorem extendAmbient_snd_apply_aux (w : SobolevAmbient Ω) (i : Fin 2) :
    (extendAmbient hΩ w).snd i = extendL2 hΩ (w.snd i) := rfl

theorem extendAmbient_fst (w : SobolevAmbient Ω) :
    (extendAmbient hΩ w).fst = extendL2 hΩ w.fst := extendAmbient_fst_aux hΩ w

theorem extendAmbient_snd_apply (w : SobolevAmbient Ω) (i : Fin 2) :
    (extendAmbient hΩ w).snd i = extendL2 hΩ (w.snd i) := extendAmbient_snd_apply_aux hΩ w i

/-- View a smooth compactly supported test function as a test function on a larger open set. -/
@[expose] def enlargeTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hΩ : Ω ≤ M) (φ : 𝓓(Ω, E)) : 𝓓(M, E) :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩

set_option maxHeartbeats 500000 in
private theorem extendAmbient_ofTest (φ : 𝓓(Ω, ℂ)) :
    extendAmbient hΩ (H1.ofTest φ : SobolevAmbient Ω) =
      (H1.ofTest (enlargeTest hΩ φ) : SobolevAmbient M) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact extendL2_toLp_of_zero_off hΩ (test_memLp φ) (test_memLp (enlargeTest hΩ φ))
      (fun _ hx => φ.zero_on_compl hx)
  · apply PiLp.ext
    intro i
    exact extendL2_toLp_of_zero_off hΩ (testPartial_memLp φ i) (testPartial_memLp (enlargeTest hΩ φ) i)
      (fun x hx => (testPartial_apply i φ x).symm.trans ((testPartial i φ).zero_on_compl hx))

/-- The isometric inclusion of the Dirichlet form domain into the space of jets. -/
def H10.jetInclusion (M : Opens Point) : H10 M →ₗᵢ[ℂ] SobolevAmbient M :=
  (H1 M).subtypeₗᵢ.comp (H10 M).subtypeₗᵢ

private theorem extendAmbient_mem_dirichlet (u : H10 Ω) :
    extendAmbient hΩ (u.val : SobolevAmbient Ω) ∈ (H10.jetInclusion M).toLinearMap.range := by
  let S := (H10.jetInclusion M).toLinearMap.range
  let J := (extendAmbient hΩ).comp (H1 Ω).subtypeL
  have hclosed : IsClosed (S : Set (SobolevAmbient M)) := by
    have hclosedH10 := Submodule.isClosed_topologicalClosure
      (Submodule.span ℂ (Set.range (H1.ofTest (Ω := M))))
    have hS : (S : Set (SobolevAmbient M)) = Subtype.val '' (H10 M : Set (H1 M)) := by
      ext z
      constructor
      · rintro ⟨⟨w, hw⟩, rfl⟩
        exact ⟨w, hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, hw⟩, rfl⟩
    rw [hS]
    exact (isClosed_H1 M).isClosedEmbedding_subtypeVal.isClosedMap _ hclosedH10
  have hspan : Submodule.span ℂ (Set.range (H1.ofTest (Ω := Ω))) ≤ S.comap J.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨φ, rfl⟩
    change extendAmbient hΩ (H1.ofTest φ : SobolevAmbient Ω) ∈ S
    rw [extendAmbient_ofTest hΩ φ]
    exact ⟨⟨H1.ofTest (enlargeTest hΩ φ), H1.ofTest_mem_H10 _⟩, rfl⟩
  exact (Submodule.topologicalClosure_minimal _ hspan (hclosed.preimage J.continuous)) u.property

/-- Zero extension carries `H¹₀(Ω)` to `H¹₀(M)` for nested open sets. -/
def extendH10 (hΩ : Ω ≤ M) : H10 Ω →ₗ[ℂ] H10 M :=
  let j := H10.jetInclusion M
  let A := (extendAmbient hΩ).toLinearMap.comp (H10.jetInclusion Ω).toLinearMap
  (LinearEquiv.ofInjective j.toLinearMap j.injective).symm.toLinearMap.comp
    (A.codRestrict j.toLinearMap.range (extendAmbient_mem_dirichlet hΩ))

private theorem extendH10_apply_ambient (u : H10 Ω) :
    H10.jetInclusion M (extendH10 hΩ u) = extendAmbient hΩ (H10.jetInclusion Ω u) := by
  let j := H10.jetInclusion M
  let e := LinearEquiv.ofInjective j.toLinearMap j.injective
  let z : j.toLinearMap.range := ⟨extendAmbient hΩ (H10.jetInclusion Ω u), extendAmbient_mem_dirichlet hΩ u⟩
  change j (e.symm z) = z.val
  exact congrArg Subtype.val (e.apply_symm_apply z)

theorem value_extendH10 (u : H10 Ω) :
    H10.value M (extendH10 hΩ u) = extendL2 hΩ (H10.value Ω u) := by
  exact congrArg WithLp.fst (extendH10_apply_ambient hΩ u)

theorem gradient_extendH10 (u : H10 Ω) (i : Fin 2) :
    H1.gradient M (extendH10 hΩ u : H1 M) i = extendL2 hΩ (H1.gradient Ω (u : H1 Ω) i) := by
  exact congrArg (fun w : SobolevAmbient M => w.snd i) (extendH10_apply_ambient hΩ u)

end PlanarEigenvalueComparison
