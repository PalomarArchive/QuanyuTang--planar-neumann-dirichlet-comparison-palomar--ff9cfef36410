module

public import PlanarEigenvalueComparison.Poincare
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # The closed space of rotated gradients -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

/-- The clockwise quarter-turn `(g₀,g₁) ↦ (g₁,-g₀)` on square-integrable fields. -/
def rotateField (Ω : Opens Point) : GradientL2 Ω ≃ₗᵢ[ℂ] GradientL2 Ω where
  toFun g := WithLp.toLp 2 ![g 1, -g 0]
  invFun g := WithLp.toLp 2 ![-g 1, g 0]
  left_inv g := by apply PiLp.ext; intro i; fin_cases i <;> simp
  right_inv g := by apply PiLp.ext; intro i; fin_cases i <;> simp
  map_add' u v := by apply PiLp.ext; intro i; fin_cases i <;> simp [add_comm]
  map_smul' c u := by apply PiLp.ext; intro i; fin_cases i <;> simp
  norm_map' g := by
    change ‖(WithLp.toLp 2 ![g 1, -g 0] : GradientL2 Ω)‖ = ‖g‖
    have he : ‖WithLp.toLp 2 ![g 1, -g 0]‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [add_comm]
    have h := congrArg Real.sqrt he
    simpa only [Real.sqrt_sq (norm_nonneg _)] using h

theorem rotateField_apply_zero (g : GradientL2 Ω) : rotateField Ω g 0 = g 1 := rfl
theorem rotateField_apply_one (g : GradientL2 Ω) : rotateField Ω g 1 = -g 0 := rfl
theorem rotateField_symm_apply_zero (g : GradientL2 Ω) : (rotateField Ω).symm g 0 = -g 1 := rfl
theorem rotateField_symm_apply_one (g : GradientL2 Ω) : (rotateField Ω).symm g 1 = g 0 := rfl

/-- The clockwise rotated weak gradient. -/
def rotatedGradient (Ω : Opens Point) : H1 Ω →L[ℂ] GradientL2 Ω :=
  (rotateField Ω).toLinearIsometry.toContinuousLinearMap.comp (H1.gradient Ω)

set_option maxHeartbeats 1300000 in
private theorem exists_zeroMean_same_gradient (hb : Bornology.IsBounded (Ω : Set Point))
    (hne : (Ω : Set Point).Nonempty) (f : H1 Ω) :
    ∃ u : zeroMean hb, H1.gradient Ω (u : H1 Ω) = H1.gradient Ω f := by
  let e := planeWaveH1 hb (0 : Point)
  let m := ((volume : Measure Point).real (Ω : Set Point) : ℂ)
  have hm : m ≠ 0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos
    (Ω.isOpen.measure_ne_zero volume hne) hb.measure_lt_top.ne).ne'
  have he : H1.gradient Ω e = 0 := by
    apply PiLp.ext
    intro i
    simpa [e] using gradient_planeWaveH1 hb (0 : Point) i
  have hmean : integralValue hb e = m := by
    rw [integralValue_apply]
    have he' : (H1.value Ω e : Point → ℂ) =ᵐ[volume.restrict (Ω : Set Point)] fun _ => (1 : ℂ) := by
      filter_upwards [value_planeWaveH1_ae hb (0 : Point)] with x hx
      simpa [planeWave] using hx
    rw [integral_congr_ae he', integral_const, measureReal_restrict_apply_univ, Complex.real_smul, mul_one]
  let c := (integralValue hb f) / m
  have hu : f - c • e ∈ zeroMean hb := by
    change integralValue hb (f - c • e) = 0
    rw [map_sub, map_smul, smul_eq_mul, hmean, div_mul_cancel₀ _ hm, sub_self]
  refine ⟨⟨f - c • e, hu⟩, ?_⟩
  rw [map_sub, map_smul, he, smul_zero, sub_zero]

set_option maxHeartbeats 1400000 in
/-- On a bounded connected Lipschitz domain the rotated gradient has closed range. -/
theorem isClosed_range_rotatedGradient (hΩ : IsAdmissible Ω) :
    IsClosed ((rotatedGradient Ω).range : Set (GradientL2 Ω)) := by
  let hb := hΩ.2.2.1
  let A := (rotatedGradient Ω).domRestrict (zeroMean hb)
  have hrange : (rotatedGradient Ω).range = A.range := by
    ext y
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨u, hu⟩ := exists_zeroMean_same_gradient hb hΩ.2.1.nonempty f
      exact ⟨u, congrArg (fun z : GradientL2 Ω => rotateField Ω z) hu⟩
    · rintro ⟨u, rfl⟩
      exact ⟨(u : H1 Ω), rfl⟩
  obtain ⟨C, hC, hp⟩ := poincare_zeroMean hb hΩ.2.1 hΩ.2.2.2
  have hanti : AntilipschitzWith ⟨C, hC.le⟩ A := A.antilipschitz_of_bound fun u => by
    have hmean : ∫ x in (Ω : Set Point), H1.value Ω (u : H1 Ω) x = 0 :=
      (integralValue_apply hb u).symm.trans u.property
    have he : ‖A u‖ = ‖H1.gradient Ω (u : H1 Ω)‖ :=
      (rotateField Ω).norm_map _
    rw [he]
    exact hp u hmean
  rw [hrange]
  exact hanti.isClosed_range A.uniformContinuous

set_option maxHeartbeats 1700000 in
/-- Remove the orthogonal projection onto the rotated gradients. Rotating
the remaining field backward makes it orthogonal to all weak gradients. -/
theorem exists_rotatedGradient_projection (hΩ : IsAdmissible Ω) (W : GradientL2 Ω) :
    ∃ ψ : H1 Ω, ∀ v : H1 Ω,
      ⟪H1.gradient Ω v, (rotateField Ω).symm (W - rotatedGradient Ω ψ)⟫_ℂ = 0 := by
  let A := rotatedGradient Ω
  let R := A.range
  let _ : CompleteSpace R := (isClosed_range_rotatedGradient hΩ).completeSpace_coe
  let p := R.orthogonalProjectionOnto W
  obtain ⟨ψ, hψ⟩ := p.property
  refine ⟨ψ, fun v => ?_⟩
  have hW := R.sub_starProjection_mem_orthogonal W
  have hW' : W - A ψ ∈ Rᗮ := by
    rw [show A ψ = R.starProjection W from hψ]
    exact hW
  have he := (rotateField Ω).inner_map_map (H1.gradient Ω v) ((rotateField Ω).symm (W - A ψ))
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  exact he.symm.trans (hW' (A v) ⟨v, rfl⟩)

set_option maxHeartbeats 1550000 in
private def rotatedGradientEquiv (hΩ : IsAdmissible Ω) :
    zeroMean hΩ.2.2.1 ≃L[ℂ] (rotatedGradient Ω).range := by
  let A := rotatedGradient Ω
  let R := A.range
  let _ : CompleteSpace R := (isClosed_range_rotatedGradient hΩ).completeSpace_coe
  let B := (A.domRestrict (zeroMean hΩ.2.2.1)).codRestrict R fun u => ⟨u.val, rfl⟩
  have hi : Function.Injective B := by
    intro u v h
    have hEq : rotateField Ω (H1.gradient Ω (u : H1 Ω)) = rotateField Ω (H1.gradient Ω (v : H1 Ω)) :=
      congrArg (fun w : R => (w : GradientL2 Ω)) h
    exact zeroMean_gradient_injective hΩ.2.2.1 hΩ.2.1 ((rotateField Ω).injective hEq)
  have hs : Function.Surjective B := by
    intro w
    obtain ⟨v, hv⟩ := w.property
    obtain ⟨u, hu⟩ := exists_zeroMean_same_gradient hΩ.2.2.1 hΩ.2.1.nonempty v
    exact ⟨u, Subtype.ext ((congrArg (fun z : GradientL2 Ω => rotateField Ω z) hu).trans hv)⟩
  exact ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)

set_option maxHeartbeats 950000 in
/-- A bounded, complex-linear choice of the zero-mean stream function on
the range of the rotated gradient, composed with its orthogonal projection. -/
@[no_expose]
def normalizedStream (hΩ : IsAdmissible Ω) : GradientL2 Ω →L[ℂ] H1 Ω := by
  let R := (rotatedGradient Ω).range
  let _ : CompleteSpace R := (isClosed_range_rotatedGradient hΩ).completeSpace_coe
  exact (zeroMean hΩ.2.2.1).subtypeL.comp ((rotatedGradientEquiv hΩ).symm.toContinuousLinearMap.comp R.orthogonalProjectionOnto)

set_option maxHeartbeats 1300000 in
theorem rotatedGradient_normalizedStream (hΩ : IsAdmissible Ω) {W : GradientL2 Ω}
    (hW : W ∈ (rotatedGradient Ω).range) : rotatedGradient Ω (normalizedStream hΩ W) = W := by
  let R := (rotatedGradient Ω).range
  let _ : CompleteSpace R := (isClosed_range_rotatedGradient hΩ).completeSpace_coe
  let e := rotatedGradientEquiv hΩ
  let p := R.orthogonalProjectionOnto W
  have he (v : zeroMean hΩ.2.2.1) : (e v : GradientL2 Ω) = rotatedGradient Ω (v : H1 Ω) := by
    unfold e rotatedGradientEquiv
    rfl
  have hval : normalizedStream hΩ W = (e.symm p : H1 Ω) := rfl
  rw [hval, ← he, e.apply_symm_apply]
  exact R.starProjection_eq_self_iff.mpr hW

end PlanarEigenvalueComparison
