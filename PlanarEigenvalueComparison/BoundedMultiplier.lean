module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Tactic.Ring

/-! # Multiplication by a bounded measurable coefficient on complex `L²` -/

public noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {m : X → ℂ} {C : ℝ}

private theorem memLp_mul_bounded (hm : AEStronglyMeasurable m μ) (hb : ∀ᵐ x ∂μ, ‖m x‖ ≤ C)
    (u : Lp ℂ 2 μ) : MemLp (fun x => m x * u x) 2 μ := by
  exact (Lp.memLp u).of_le_mul (hm.mul (Lp.aestronglyMeasurable u))
    (hb.mono fun x hx => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private def mulL2Value (hm : AEStronglyMeasurable m μ) (hb : ∀ᵐ x ∂μ, ‖m x‖ ≤ C)
    (u : Lp ℂ 2 μ) : Lp ℂ 2 μ := (memLp_mul_bounded hm hb u).toLp _

private theorem mulL2Value_ae (hm : AEStronglyMeasurable m μ) (hb : ∀ᵐ x ∂μ, ‖m x‖ ≤ C)
    (u : Lp ℂ 2 μ) : mulL2Value hm hb u =ᵐ[μ] fun x => m x * u x :=
  (memLp_mul_bounded hm hb u).coeFn_toLp

private def mulL2Linear (hm : AEStronglyMeasurable m μ) (hb : ∀ᵐ x ∂μ, ‖m x‖ ≤ C) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := mulL2Value hm hb
  map_add' u v := by
    apply Lp.ext
    filter_upwards [mulL2Value_ae hm hb (u + v), mulL2Value_ae hm hb u, mulL2Value_ae hm hb v,
      Lp.coeFn_add u v, Lp.coeFn_add (mulL2Value hm hb u) (mulL2Value hm hb v)] with x hsum hu hv h₁ h₂
    rw [hsum, h₁, h₂, Pi.add_apply, Pi.add_apply, hu, hv, mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [mulL2Value_ae hm hb (c • u), mulL2Value_ae hm hb u,
      Lp.coeFn_smul c u, Lp.coeFn_smul c (mulL2Value hm hb u)] with x hc hu h₁ h₂
    simp only [RingHom.id_apply] at h₂ ⊢
    rw [hc, h₁, h₂, Pi.smul_apply, Pi.smul_apply, hu, smul_eq_mul, smul_eq_mul]
    ring

/-- Pointwise multiplication by a measurable coefficient with an a.e. bound. -/
def mulL2 (hm : AEStronglyMeasurable m μ) (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μ, ‖m x‖ ≤ C) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (mulL2Linear hm hb).mkContinuous C fun u => by
  change ‖mulL2Value hm hb u‖ ≤ C * ‖u‖
  have hnorm : eLpNorm (fun x => m x * u x) 2 μ ≤ ENNReal.ofReal C * eLpNorm (u : X → ℂ) 2 μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm.mul (Lp.aestronglyMeasurable u))
      (hb.mono fun x hx => by
        change ‖m x * u x‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)) 2
  have hf := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) hnorm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ← Lp.norm_def] at hf
  exact (Lp.norm_toLp _ (memLp_mul_bounded hm hb u)).trans_le hf

theorem mulL2_ae (hm : AEStronglyMeasurable m μ) (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μ, ‖m x‖ ≤ C)
    (u : Lp ℂ 2 μ) : mulL2 hm hC hb u =ᵐ[μ] fun x => m x * u x := mulL2Value_ae hm hb u

theorem norm_mulL2_le (hm : AEStronglyMeasurable m μ) (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μ, ‖m x‖ ≤ C) :
    ‖mulL2 hm hC hb‖ ≤ C := by
  unfold mulL2
  exact (mulL2Linear hm hb).mkContinuous_norm_le hC _

theorem inner_mulL2_left_of_real (hm : AEStronglyMeasurable m μ) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, ‖m x‖ ≤ C) (hr : ∀ x, (starRingEnd ℂ) (m x) = m x) (u v : Lp ℂ 2 μ) :
    ⟪mulL2 hm hC hb u, v⟫_ℂ = ⟪u, mulL2 hm hC hb v⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulL2_ae hm hC hb u, mulL2_ae hm hC hb v] with x hu hv
  rw [hu, hv]
  simp only [RCLike.inner_apply, map_mul, hr]
  ring

end PlanarEigenvalueComparison
