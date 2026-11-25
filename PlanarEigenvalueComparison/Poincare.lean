module

public import PlanarEigenvalueComparison.CompactForm
public import PlanarEigenvalueComparison.PlaneWaves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The zero-mean Poincaré inequality -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

section CompactComplement

variable {V H G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

private theorem bounded_below_of_compact_complement (j : V →L[ℂ] H) (a : V →L[ℂ] G)
    (hj : IsCompactOperator j) (ha : Function.Injective a)
    (hinner : ∀ v u : V, ⟪v, u⟫_ℂ = ⟪j v, j u⟫_ℂ + ⟪a v, a u⟫_ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : V, ‖v‖ ≤ C * ‖a v‖ := by
  have heq : shiftedGram j 1 = gramOperator a := by
    ext u : 1
    apply ext_inner_left ℂ
    intro v
    rw [inner_shiftedGram, inner_gramOperator, hinner, one_mul, add_sub_cancel_left]
  have hunit : IsUnit (shiftedGram j 1) := by
    apply isUnit_shiftedGram_of_trivial_kernel hj
    rw [heq]
    intro u hu
    exact (gramOperator_injective ha) (by simpa using hu)
  have hinv (u : V) : Ring.inverse (shiftedGram j 1) (gramOperator a u) = u := by
    rw [← heq]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ hunit) u
  let B := Ring.inverse (shiftedGram j 1)
  refine ⟨‖B‖ * ‖a.adjoint‖ + 1, by positivity, fun v => ?_⟩
  have hnorm : ‖v‖ = ‖B (gramOperator a v)‖ := congrArg norm (hinv v).symm
  calc
    ‖v‖ = ‖B (gramOperator a v)‖ := hnorm
    _ ≤ ‖B‖ * ‖gramOperator a v‖ := B.le_opNorm _
    _ ≤ ‖B‖ * (‖a.adjoint‖ * ‖a v‖) :=
      mul_le_mul_of_nonneg_left (a.adjoint.le_opNorm _) (norm_nonneg B)
    _ ≤ (‖B‖ * ‖a.adjoint‖ + 1) * ‖a v‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

end CompactComplement

/-- Integration of an `H¹` function over its bounded domain. -/
def integralValue {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point)) : H1 Ω →L[ℂ] ℂ :=
  (innerSL ℂ (H1.value Ω (planeWaveH1 hb 0))).comp (H1.value Ω)

theorem integralValue_apply {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point)) (u : H1 Ω) :
    integralValue hb u = ∫ x in (Ω : Set Point), H1.value Ω u x := by
  change ⟪H1.value Ω (planeWaveH1 hb 0), H1.value Ω u⟫_ℂ = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [value_planeWaveH1_ae hb (0 : Point)] with x hx
  simp [RCLike.inner_apply, hx, planeWave]

/-- The closed subspace of Sobolev functions with integral zero. -/
def zeroMean {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point)) : Submodule ℂ (H1 Ω) :=
  (integralValue hb).ker

instance {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point)) : CompleteSpace (zeroMean hb) :=
  (integralValue hb).isClosed_ker.completeSpace_coe

set_option maxHeartbeats 850000 in
theorem zeroMean_gradient_injective {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    (hconn : IsConnected (Ω : Set Point)) :
    Function.Injective ((H1.gradient Ω).domRestrict (zeroMean hb)) := by
  let a := (H1.gradient Ω).domRestrict (zeroMean hb)
  change Function.Injective a.toLinearMap
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  have hg : H1.gradient Ω (u : H1 Ω) = 0 := LinearMap.mem_ker.mp hu
  obtain ⟨c, hc⟩ := H1.ae_eq_const_of_gradient_eq_zero hconn (u : H1 Ω) hg
  have hmean : integralValue hb (u : H1 Ω) = 0 := u.property
  rw [integralValue_apply] at hmean
  rw [integral_congr_ae hc, integral_const, measureReal_restrict_apply_univ, Complex.real_smul] at hmean
  have hvol : ((volume : Measure Point).real (Ω : Set Point) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos (Ω.isOpen.measure_ne_zero volume hconn.nonempty)
      hb.measure_lt_top.ne).ne'
  have hc₀ : c = 0 := (mul_eq_zero.mp hmean).resolve_left hvol
  apply Subtype.ext
  apply H1.value_injective Ω
  change H1.value Ω (u : H1 Ω) = H1.value Ω 0
  rw [map_zero]
  apply Lp.ext
  filter_upwards [hc, Lp.coeFn_zero ℂ 2 (volume.restrict (Ω : Set Point))] with x hx hzero
  exact hx.trans (hc₀.trans hzero.symm)

set_option maxHeartbeats 650000 in
/-- The Sobolev norm of a zero-mean function on a bounded connected Lipschitz
domain is bounded by its gradient norm. -/
theorem poincare_zeroMean {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    (hconn : IsConnected (Ω : Set Point)) (hLip : HasLipschitzBoundary (Ω : Set Point)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H1 Ω, (∫ x in (Ω : Set Point), H1.value Ω u x) = 0 →
      ‖u‖ ≤ C * ‖H1.gradient Ω u‖ := by
  let a := (H1.gradient Ω).domRestrict (zeroMean hb)
  have hinner (v u : zeroMean hb) :
      ⟪v, u⟫_ℂ = ⟪formInclusion (zeroMean hb) v, formInclusion (zeroMean hb) u⟫_ℂ + ⟪a v, a u⟫_ℂ :=
    H1.inner_eq_mass_add_energy (v : H1 Ω) (u : H1 Ω)
  obtain ⟨C, hC, hbound⟩ := bounded_below_of_compact_complement (formInclusion (zeroMean hb)) a
    (formInclusion_isCompact (zeroMean hb) hb hLip) (zeroMean_gradient_injective hb hconn) hinner
  refine ⟨C, hC, fun u hu => ?_⟩
  have hzero : u ∈ zeroMean hb := (integralValue_apply hb u).trans hu
  exact hbound ⟨u, hzero⟩

end PlanarEigenvalueComparison
