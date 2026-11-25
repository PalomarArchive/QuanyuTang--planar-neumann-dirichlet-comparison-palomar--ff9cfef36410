module

public import PlanarEigenvalueComparison.ZeroExtension

/-! # Restriction of square-integrable and Sobolev functions -/

public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω M : Opens Point} (hΩ : Ω ≤ M)

include hΩ in
private theorem memLp_restrictValue (u : L2 M) :
    MemLp (u : Point → ℂ) 2 (volume.restrict (Ω : Set Point)) :=
  (Lp.memLp u).mono_measure (Measure.restrict_mono hΩ le_rfl)

private def restrictL2Value (u : L2 M) : L2 Ω := (memLp_restrictValue hΩ u).toLp _

private theorem restrictL2Value_ae (u : L2 M) :
    restrictL2Value hΩ u =ᵐ[volume.restrict (Ω : Set Point)] (u : Point → ℂ) :=
  (memLp_restrictValue hΩ u).coeFn_toLp

private def restrictL2Linear (hΩ : Ω ≤ M) : L2 M →ₗ[ℂ] L2 Ω where
  toFun := restrictL2Value hΩ
  map_add' u v := by
    apply Lp.ext
    filter_upwards [restrictL2Value_ae hΩ (u + v), restrictL2Value_ae hΩ u, restrictL2Value_ae hΩ v,
      Lp.coeFn_add (restrictL2Value hΩ u) (restrictL2Value hΩ v),
      ae_restrict_of_ae_restrict_of_subset hΩ (Lp.coeFn_add u v)] with x ha hu hv h₁ h₂
    rw [ha, h₁, h₂, Pi.add_apply, Pi.add_apply, hu, hv]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [restrictL2Value_ae hΩ (c • u), restrictL2Value_ae hΩ u,
      Lp.coeFn_smul c (restrictL2Value hΩ u),
      ae_restrict_of_ae_restrict_of_subset hΩ (Lp.coeFn_smul c u)] with x ha hu h₁ h₂
    simp only [RingHom.id_apply] at h₁ ⊢
    rw [ha, h₁, h₂, Pi.smul_apply, Pi.smul_apply, hu]

/-- Restriction of square-integrable functions is a contraction. -/
def restrictL2 (hΩ : Ω ≤ M) : L2 M →L[ℂ] L2 Ω :=
  (restrictL2Linear hΩ).mkContinuous 1 fun u => by
    change ‖restrictL2Value hΩ u‖ ≤ 1 * ‖u‖
    rw [one_mul, restrictL2Value, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
      (eLpNorm_mono_measure (u : Point → ℂ) (Measure.restrict_mono hΩ le_rfl))

theorem restrictL2_ae (u : L2 M) :
    restrictL2 hΩ u =ᵐ[volume.restrict (Ω : Set Point)] (u : Point → ℂ) := restrictL2Value_ae hΩ u

theorem norm_restrictL2_le (u : L2 M) : ‖restrictL2 hΩ u‖ ≤ ‖u‖ := by
  change ‖restrictL2Value hΩ u‖ ≤ ‖u‖
  rw [restrictL2Value, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure (u : Point → ℂ)
    (Measure.restrict_mono hΩ le_rfl))

theorem inner_extendL2_restrictL2 (u : L2 Ω) (v : L2 M) :
    ⟪extendL2 hΩ u, v⟫_ℂ = ⟪u, restrictL2 hΩ v⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have he : (fun x => ⟪(Ω : Set Point).indicator (u : Point → ℂ) x, v x⟫_ℂ) =
      (Ω : Set Point).indicator (fun x => ⟪u x, v x⟫_ℂ) := by
    funext x
    by_cases hx : x ∈ (Ω : Set Point) <;> simp [hx]
  calc
    (∫ x, ⟪extendL2 hΩ u x, v x⟫_ℂ ∂volume.restrict (M : Set Point)) =
        ∫ x, ⟪(Ω : Set Point).indicator (u : Point → ℂ) x, v x⟫_ℂ ∂volume.restrict (M : Set Point) :=
      integral_congr_ae ((extendL2_ae hΩ u).mono fun x hx => congrArg (fun z : ℂ => ⟪z, v x⟫_ℂ) hx)
    _ = ∫ x in (Ω : Set Point), ⟪u x, v x⟫_ℂ := by
      rw [he, integral_indicator Ω.isOpen.measurableSet, Measure.restrict_restrict_of_subset hΩ]
    _ = _ := integral_congr_ae ((restrictL2_ae hΩ v).mono fun x hx => congrArg (fun z : ℂ => ⟪u x, z⟫_ℂ) hx.symm)

private def restrictGradient (hΩ : Ω ≤ M) : GradientL2 M →L[ℂ] GradientL2 Ω :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => L2 Ω)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 =>
      (restrictL2 hΩ).comp (PiLp.proj 2 (fun _ : Fin 2 => L2 M) i))

private def restrictJet (hΩ : Ω ≤ M) : H1 M →L[ℂ] SobolevAmbient Ω :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (L2 Ω) (GradientL2 Ω)).symm.toContinuousLinearMap.comp
    (((restrictL2 hΩ).comp (H1.value M)).prod ((restrictGradient hΩ).comp (H1.gradient M)))

private theorem extend_realTestValue (φ : 𝓓(Ω, ℝ)) :
    extendL2 hΩ (realTestValue φ) = realTestValue (enlargeTest hΩ φ) := by
  exact extendL2_toLp_of_zero_off hΩ (realTest_memLp φ) (realTest_memLp (enlargeTest hΩ φ))
    fun x hx => by simp [image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h))]

private theorem extend_realTestPartial (φ : 𝓓(Ω, ℝ)) (i : Fin 2) :
    extendL2 hΩ (realTestValue (testPartial i φ)) = realTestValue (testPartial i (enlargeTest hΩ φ)) := by
  have he : (testPartial i (enlargeTest hΩ φ) : Point → ℝ) =
      (enlargeTest hΩ (testPartial i φ) : Point → ℝ) := by
    funext x
    rw [testPartial_apply]
    change fderiv ℝ (φ : Point → ℝ) x (EuclideanSpace.single i 1) = testPartial i φ x
    exact (testPartial_apply i φ x).symm
  rw [extend_realTestValue]
  have htest : testPartial i (enlargeTest hΩ φ) = enlargeTest hΩ (testPartial i φ) := by
    ext x
    exact congrFun he x
  rw [htest]

set_option maxHeartbeats 1050000 in
/-- Restrict a Sobolev function and all of its weak first derivatives. -/
def restrictH1 (hΩ : Ω ≤ M) : H1 M →L[ℂ] H1 Ω :=
  (restrictJet hΩ).codRestrict (H1 Ω) fun u => by
    change IsWeakGradient (restrictL2 hΩ (H1.value M u)) (restrictGradient hΩ (H1.gradient M u))
    intro i φ
    change ⟪realTestValue (testPartial i φ), restrictL2 hΩ (H1.value M u)⟫_ℂ =
      -⟪realTestValue φ, restrictL2 hΩ (H1.gradient M u i)⟫_ℂ
    rw [← inner_extendL2_restrictL2, ← inner_extendL2_restrictL2, extend_realTestPartial, extend_realTestValue]
    exact u.property i (enlargeTest hΩ φ)

private theorem value_restrictH1_aux (u : H1 M) :
    H1.value Ω (restrictH1 hΩ u) = restrictL2 hΩ (H1.value M u) := rfl

private theorem gradient_restrictH1_aux (u : H1 M) (i : Fin 2) :
    H1.gradient Ω (restrictH1 hΩ u) i = restrictL2 hΩ (H1.gradient M u i) := rfl

theorem value_restrictH1 (u : H1 M) :
    H1.value Ω (restrictH1 hΩ u) = restrictL2 hΩ (H1.value M u) := value_restrictH1_aux hΩ u

theorem gradient_restrictH1 (u : H1 M) (i : Fin 2) :
    H1.gradient Ω (restrictH1 hΩ u) i = restrictL2 hΩ (H1.gradient M u i) := gradient_restrictH1_aux hΩ u i

theorem restrictL2_extendL2 (u : L2 Ω) : restrictL2 hΩ (extendL2 hΩ u) = u := by
  apply Lp.ext
  filter_upwards [restrictL2_ae hΩ (extendL2 hΩ u),
    ae_restrict_of_ae_restrict_of_subset hΩ (extendL2_ae hΩ u), ae_restrict_mem Ω.isOpen.measurableSet]
    with x hx hy hz
  rw [hx, hy, indicator_of_mem hz]

theorem restrictH1_extendH10 (u : H10 Ω) : restrictH1 hΩ (extendH10 hΩ u : H1 M) = (u : H1 Ω) := by
  apply H1.value_injective Ω
  rw [value_restrictH1]
  change restrictL2 hΩ (H10.value M (extendH10 hΩ u)) = H10.value Ω u
  rw [value_extendH10, restrictL2_extendL2]

theorem restrictH1_extendH10_eq_zero_of_disjoint {D : Opens Point} (hDM : D ≤ M)
    (hD : Disjoint (Ω : Set Point) (D : Set Point)) (u : H10 Ω) :
    restrictH1 hDM (extendH10 hΩ u : H1 M) = 0 := by
  apply H1.value_injective D
  rw [value_restrictH1, map_zero]
  change restrictL2 hDM (H10.value M (extendH10 hΩ u)) = 0
  rw [value_extendH10]
  apply Lp.ext
  filter_upwards [restrictL2_ae hDM (extendL2 hΩ (H10.value Ω u)),
    ae_restrict_of_ae_restrict_of_subset hDM (extendL2_ae hΩ (H10.value Ω u)),
    ae_restrict_mem D.isOpen.measurableSet, Lp.coeFn_zero ℂ 2 (volume.restrict (D : Set Point))] with x hx hy hD' hz
  rw [hx, hy, indicator_of_notMem (fun h => Set.disjoint_left.mp hD h hD'), hz]
  rfl

theorem value_restrict_extendH10_ae {D : Opens Point} (hDM : D ≤ M) (u : H10 Ω) :
    H1.value D (restrictH1 hDM (extendH10 hΩ u : H1 M)) =ᵐ[volume.restrict (D : Set Point)]
      (Ω : Set Point).indicator (H1.value Ω (u : H1 Ω) : Point → ℂ) := by
  rw [value_restrictH1]
  change (restrictL2 hDM (H10.value M (extendH10 hΩ u)) : Point → ℂ) =ᵐ[_] _
  rw [value_extendH10]
  exact (restrictL2_ae hDM _).trans (ae_restrict_of_ae_restrict_of_subset hDM (extendL2_ae hΩ _))

theorem gradient_restrict_extendH10_ae {D : Opens Point} (hDM : D ≤ M) (u : H10 Ω) (i : Fin 2) :
    H1.gradient D (restrictH1 hDM (extendH10 hΩ u : H1 M)) i =ᵐ[volume.restrict (D : Set Point)]
      (Ω : Set Point).indicator (H1.gradient Ω (u : H1 Ω) i : Point → ℂ) := by
  rw [gradient_restrictH1, gradient_extendH10]
  exact (restrictL2_ae hDM _).trans (ae_restrict_of_ae_restrict_of_subset hDM (extendL2_ae hΩ _))

theorem extendH10_ofTest_coe (φ : 𝓓(Ω, ℂ)) :
    (extendH10 hΩ (⟨H1.ofTest φ, H1.ofTest_mem_H10 φ⟩ : H10 Ω) : H1 M) = H1.ofTest (enlargeTest hΩ φ) := by
  apply H1.value_injective M
  change H10.value M (extendH10 hΩ (⟨H1.ofTest φ, H1.ofTest_mem_H10 φ⟩ : H10 Ω)) = _
  rw [value_extendH10]
  change extendL2 hΩ (H1.value Ω (H1.ofTest φ)) = H1.value M (H1.ofTest (enlargeTest hΩ φ))
  rw [H1.value_ofTest, H1.value_ofTest]
  exact extendL2_toLp_of_zero_off hΩ (test_memLp φ) (test_memLp (enlargeTest hΩ φ))
    fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h))

end PlanarEigenvalueComparison
