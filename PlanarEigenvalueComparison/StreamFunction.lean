module

public import PlanarEigenvalueComparison.ExteriorPotential
public import PlanarEigenvalueComparison.StreamFourier
public import PlanarEigenvalueComparison.SmoothWaveTraces
import Mathlib.Tactic.FinCases

/-! # Stream functions of divergence-free fields with zero component flux -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 6

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

set_option maxHeartbeats 1750000 in
private theorem restrictH1_gradient_of_global_stream (ψ : H1 WholePlane) (W : GradientL2 Ω)
    (h₀ : H1.gradient WholePlane ψ 0 =ᵐ[wholePlaneMeasure] fun x => -((Ω : Set Point).indicator (W 1 : Point → ℂ) x))
    (h₁ : H1.gradient WholePlane ψ 1 =ᵐ[wholePlaneMeasure] (Ω : Set Point).indicator (W 0 : Point → ℂ)) :
    H1.gradient Ω (restrictH1 (show Ω ≤ WholePlane from le_top) ψ) = (rotateField Ω).symm W := by
  let hΩ : Ω ≤ WholePlane := le_top
  have hmem := ae_restrict_mem (μ := (volume : Measure Point)) Ω.isOpen.measurableSet
  have h₀' : H1.gradient Ω (restrictH1 hΩ ψ) 0 = -W 1 := by
    rw [gradient_restrictH1]
    apply Lp.ext
    filter_upwards [restrictL2_ae hΩ (H1.gradient WholePlane ψ 0), ae_restrict_of_ae_restrict_of_subset hΩ h₀,
      hmem, Lp.coeFn_neg (W 1)] with x hx hy hz hn
    rw [hx, hy, hn, Pi.neg_apply, indicator_of_mem hz]
  have h₁' : H1.gradient Ω (restrictH1 hΩ ψ) 1 = W 0 := by
    rw [gradient_restrictH1]
    apply Lp.ext
    filter_upwards [restrictL2_ae hΩ (H1.gradient WholePlane ψ 1), ae_restrict_of_ae_restrict_of_subset hΩ h₁,
      hmem] with x hx hy hz
    rw [hx, hy, indicator_of_mem hz]
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h₀'.trans (rotateField_symm_apply_zero W).symm
  · exact h₁'.trans (rotateField_symm_apply_one W).symm

set_option maxHeartbeats 2400000 in
/-- On a bounded connected Lipschitz domain, the rotated gradients are
exactly the divergence-free fields with all component fluxes zero. -/
theorem exists_stream_of_zeroFlux (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point))
    {W : GradientL2 Ω} (hW : HasZeroDivergence W)
    (hχW : ∀ C : exteriorComponents (Ω : Set Point), componentFlux χ C W = 0) :
    ∃ ψ : H1 Ω, rotatedGradient Ω ψ = W := by
  classical
  let _ : Fintype (exteriorComponents (Ω : Set Point)) :=
    (finite_exteriorComponents Ω.isOpen hΩ.2.1.nonempty hΩ.2.2.1 hΩ.2.2.2).fintype
  obtain ⟨g, hg⟩ := exists_rotatedGradient_projection hΩ W
  let V := W - rotatedGradient Ω g
  let U := (rotateField Ω).symm V
  obtain ⟨ψ, h₀, h₁⟩ := exists_global_stream_of_normal_orthogonal hΩ.2.2.1 (W := U) hg
  have hμ : ae (volume : Measure Point) ≤ ae wholePlaneMeasure := by rw [wholePlaneMeasure_eq_volume]
  have hgrad (i : Fin 2) : VanishesOutside (closure (Ω : Set Point)) (H1.gradient WholePlane ψ i) := by
    fin_cases i
    · filter_upwards [h₀.filter_mono hμ] with x hx
      intro hnot
      change H1.gradient WholePlane ψ 0 x = 0
      rw [hx, indicator_of_notMem (fun h => hnot (subset_closure h)), neg_zero]
    · filter_upwards [h₁.filter_mono hμ] with x hx
      intro hnot
      change H1.gradient WholePlane ψ 1 x = 0
      rw [hx, indicator_of_notMem (fun h => hnot (subset_closure h))]
  let u := restrictH1 (show Ω ≤ WholePlane from le_top) ψ
  have hu : H1.gradient Ω u = -V := by
    have h := restrictH1_gradient_of_global_stream ψ U h₀ h₁
    change H1.gradient Ω u = (rotateField Ω).symm U at h
    rw [h]
    apply PiLp.ext
    intro i
    fin_cases i
    · change (rotateField Ω).symm U 0 = (-V) 0
      rw [rotateField_symm_apply_zero, show U 1 = V 0 from rotateField_symm_apply_one V, PiLp.neg_apply]
    · change (rotateField Ω).symm U 1 = (-V) 1
      rw [rotateField_symm_apply_one, show U 0 = -V 1 from rotateField_symm_apply_zero V, PiLp.neg_apply]
  obtain ⟨c, hc⟩ := exists_exterior_constants_sub_mem_H10 hΩ χ ψ hgrad
  have hV (v : H1 Ω) (hv : v ∈ H10 Ω) : ⟪H1.gradient Ω v, V⟫_ℂ = 0 := by
    change ⟪H1.gradient Ω v, W - rotatedGradient Ω g⟫_ℂ = 0
    rw [inner_sub_right, hW v hv]
    exact sub_eq_zero.mpr (tangentialForm_of_left_mem_H10 hv g).symm
  have hχV (C : exteriorComponents (Ω : Set Point)) : ⟪H1.gradient Ω (χ.sobolev Ω C), V⟫_ℂ = 0 := by
    change ⟪H1.gradient Ω (χ.sobolev Ω C), W - rotatedGradient Ω g⟫_ℂ = 0
    rw [inner_sub_right, show ⟪H1.gradient Ω (χ.sobolev Ω C), W⟫_ℂ = 0 from hχW C]
    exact sub_eq_zero.mpr (χ.tangential_zero hΩ C g).symm
  have he : ⟪H1.gradient Ω u, V⟫_ℂ = 0 := by
    have hz := hV (u - ∑ C, c C • χ.sobolev Ω C) hc
    rw [map_sub, inner_sub_left, map_sum, sum_inner] at hz
    simp only [map_smul, inner_smul_left, hχV, mul_zero, Finset.sum_const_zero, sub_zero] at hz
    exact hz
  rw [hu, inner_neg_left, neg_eq_zero] at he
  have hV₀ := (inner_self_eq_zero (𝕜 := ℂ)).mp he
  exact ⟨g, (sub_eq_zero.mp hV₀).symm⟩

end PlanarEigenvalueComparison
