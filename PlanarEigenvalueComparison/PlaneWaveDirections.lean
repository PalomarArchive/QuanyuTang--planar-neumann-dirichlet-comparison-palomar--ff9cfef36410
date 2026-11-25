module

public import PlanarEigenvalueComparison.PlaneWaves
import PlanarEigenvalueComparison.HermitianIndex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A strictly negative direction from two plane waves -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

private def circleFrequency (κ θ : ℝ) : Point := WithLp.toLp 2 ![κ * Real.cos θ, κ * Real.sin θ]

private theorem continuous_circleFrequency (κ : ℝ) : Continuous (circleFrequency κ) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const.mul Real.continuous_cos
  · exact continuous_const.mul Real.continuous_sin

private theorem norm_sq_circleFrequency (κ θ : ℝ) : ‖circleFrequency κ θ‖ ^ 2 = κ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (κ * Real.cos θ) ^ 2 + (κ * Real.sin θ) ^ 2 = _
  calc
    _ = κ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

set_option maxHeartbeats 750000 in
/-- At every positive energy the weak Helmholtz solution space has a negative
direction for the shifted form. -/
theorem exists_negative_helmholtz_direction {Ω : Opens Point}
    (hb : Bornology.IsBounded (Ω : Set Point)) (hne : (Ω : Set Point).Nonempty) {s : ℝ} (hs : 0 < s) :
    ∃ u : H1 Ω, u ∈ helmholtzSolutions Ω s ∧ (helmholtzForm Ω s u u).re < 0 := by
  let κ := Real.sqrt s
  let K := circleFrequency κ 0
  have hκ : 0 < κ := Real.sqrt_pos.2 hs
  have hK : ‖K‖ ^ 2 = s := (norm_sq_circleFrequency κ 0).trans (Real.sq_sqrt hs.le)
  let g (θ : ℝ) := mass Ω (planeWaveH1 hb K) (planeWaveH1 hb (circleFrequency κ θ))
  have hg : Continuous g := (continuous_mass_planeWaveH1 hb K).comp (continuous_circleFrequency κ)
  have hΩvol : (volume : Measure Point).real (Ω : Set Point) ≠ 0 := by
    exact (ENNReal.toReal_pos (Ω.isOpen.measure_ne_zero volume hne) hb.measure_lt_top.ne).ne'
  have hg₀ : g 0 ≠ 0 := by
    change mass Ω (planeWaveH1 hb K) (planeWaveH1 hb K) ≠ 0
    rw [mass_planeWaveH1_self]
    exact Complex.ofReal_ne_zero.mpr hΩvol
  have hopen : IsOpen {θ | g θ ≠ 0} := (isClosed_eq hg continuous_const).isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 hg₀
  obtain ⟨θ, hθ, hθ'⟩ := exists_between (lt_min hδ Real.pi_pos)
  have hθmem : θ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ]
    exact hθ'.trans_le (min_le_left _ _)
  let L := circleFrequency κ θ
  have hL : ‖L‖ ^ 2 = s := (norm_sq_circleFrequency κ θ).trans (Real.sq_sqrt hs.le)
  have hKL : K ≠ L := by
    intro h
    have hy := congrArg (fun x : Point => x 1) h
    change κ * Real.sin 0 = κ * Real.sin θ at hy
    rw [Real.sin_zero, mul_zero] at hy
    exact (mul_pos hκ (Real.sin_pos_of_pos_of_lt_pi hθ (hθ'.trans_le (min_le_right _ _)))).ne' hy.symm
  let V := helmholtzSolutions Ω s
  let q := (helmholtzForm Ω s).domRestrict₁₂ V V
  let e : V := ⟨planeWaveH1 hb K, planeWaveH1_mem_helmholtzSolutions hb s K hK⟩
  let f : V := ⟨planeWaveH1 hb L, planeWaveH1_mem_helmholtzSolutions hb s L hL⟩
  have hee : q e e = 0 := by
    change helmholtzForm Ω s (planeWaveH1 hb K) (planeWaveH1 hb K) = 0
    rw [helmholtzForm_planeWaveH1, real_inner_self_eq_norm_sq, hK, sub_self, Complex.ofReal_zero, zero_mul]
  have hpair : q e f ≠ 0 := by
    change helmholtzForm Ω s (planeWaveH1 hb K) (planeWaveH1 hb L) ≠ 0
    rw [helmholtzForm_planeWaveH1]
    have hdot : ⟪K, L⟫_ℝ - s = -‖K - L‖ ^ 2 / 2 := by
      linarith [norm_sub_sq_real K L]
    have hcoef : ⟪K, L⟫_ℝ - s < 0 := by
      rw [hdot]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hKL)) 2))
        (by norm_num)
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hcoef.ne) (hball hθmem)
  have hq : q.IsSymm := (helmholtzForm_isSymm Ω s).domRestrict V
  have he : e ∉ radical q := fun h => hpair (hq.eq_iff.mp (mem_radical.mp h f))
  obtain ⟨u, hu⟩ := exists_negative_vector_of_isotropic hq he hee
  exact ⟨u, u.property, hu⟩

end PlanarEigenvalueComparison
