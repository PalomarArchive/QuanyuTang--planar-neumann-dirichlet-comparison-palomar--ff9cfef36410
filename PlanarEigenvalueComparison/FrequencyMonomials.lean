module

public import PlanarEigenvalueComparison.FourierEnergy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Coordinate monomials and finite geometric sums in Fourier variables -/

@[expose] public noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace PlanarEigenvalueComparison

/-- One coordinate of the tensor power of an angular frequency. -/
def frequencyMonomial {r : ℕ} (α : Fin r → Fin 2) (η : Point) : ℝ :=
  ∏ j, angularFrequency η (α j)

theorem continuous_frequencyMonomial {r : ℕ} (α : Fin r → Fin 2) :
    Continuous (frequencyMonomial α) := by
  have hc : Continuous (fun _ : Point => (2 * Real.pi : ℝ)) := continuous_const
  have h : Continuous angularFrequency := hc.smul continuous_id
  exact continuous_finsetProd _ fun j _ => (PiLp.continuous_apply 2 _ (α j)).comp h

theorem sum_frequencyMonomial_mul (r : ℕ) (η ζ : Point) :
    (∑ α : Fin r → Fin 2, frequencyMonomial α η * frequencyMonomial α ζ) =
      ⟪angularFrequency η, angularFrequency ζ⟫_ℝ ^ r := by
  classical
  simp_rw [frequencyMonomial, ← Finset.prod_mul_distrib]
  have h : ⟪angularFrequency η, angularFrequency ζ⟫_ℝ =
      ∑ i : Fin 2, angularFrequency η i * angularFrequency ζ i := by
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  rw [h, Fintype.sum_pow]

theorem sum_frequencyMonomial_sq (r : ℕ) (η : Point) :
    (∑ α : Fin r → Fin 2, frequencyMonomial α η ^ 2) = frequencyEnergy η ^ r := by
  simp only [pow_two (frequencyMonomial _ _), sum_frequencyMonomial_mul]
  rw [real_inner_self_eq_norm_sq, frequencyEnergy]

/-- The degree-`< n` sum of the geometric kernel at a pairwise scalar product. -/
def geometricPartial (s z : ℝ) (n : ℕ) : ℝ := s⁻¹ * ∑ r ∈ Finset.range n, (z / s) ^ r

theorem geometricPartial_eq_sum (s z : ℝ) (n : ℕ) :
    geometricPartial s z n = ∑ r ∈ Finset.range n, s⁻¹ ^ (r + 1) * z ^ r := by
  rw [geometricPartial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [div_eq_mul_inv, mul_pow, pow_succ]
  ring

theorem geometricPartial_mul_gap {s z : ℝ} (hs : s ≠ 0) (n : ℕ) :
    geometricPartial s z n * (s - z) = 1 - (z / s) ^ n := by
  have hgap : s⁻¹ * (s - z) = 1 - z / s := by field_simp
  rw [geometricPartial, mul_comm s⁻¹, mul_assoc, hgap, geom_sum_mul_neg]

theorem tendsto_geometricPartial {s z : ℝ} (hs : 0 < s) (hz : |z| < s) :
    Tendsto (geometricPartial s z) atTop (𝓝 (s - z)⁻¹) := by
  have hgap : s - z ≠ 0 := (sub_pos.mpr ((le_abs_self z).trans_lt hz)).ne'
  have hratio : |z / s| < 1 := by
    rw [abs_div, abs_of_pos hs, div_lt_iff₀ hs, one_mul]
    exact hz
  have ht : Tendsto (fun n : ℕ => (z / s) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [Real.norm_eq_abs]; exact hratio)
  have he (n : ℕ) : geometricPartial s z n = (1 - (z / s) ^ n) * (s - z)⁻¹ := by
    rw [← geometricPartial_mul_gap hs.ne', mul_assoc, mul_inv_cancel₀ hgap, mul_one]
  have hfun : geometricPartial s z = fun n => (1 - (z / s) ^ n) * (s - z)⁻¹ := funext he
  rw [hfun]
  simpa only [sub_zero, one_mul] using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const (s - z)⁻¹

theorem norm_geometricPartial_le {s z b : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hb1 : b < 1)
    (hz : |z / s| ≤ b) (n : ℕ) : |geometricPartial s z n| ≤ s⁻¹ * (1 - b)⁻¹ := by
  have hs' : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
  rw [geometricPartial, abs_mul, abs_of_nonneg hs']
  apply mul_le_mul_of_nonneg_left _ hs'
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hbound : (∑ r ∈ Finset.range n, |(z / s) ^ r|) ≤ ∑ r ∈ Finset.range n, b ^ r := by
    apply Finset.sum_le_sum
    intro r _
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hz r
  apply hbound.trans
  have hgap : 0 < 1 - b := sub_pos.mpr hb1
  rw [inv_eq_one_div, le_div_iff₀ hgap, geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hb _)

theorem geometricPartial_weight_sq_le {s : ℝ} (hs : 0 < s) (η : Point) (n : ℕ) :
    geometricPartial s (frequencyEnergy η) n * frequencyWeight s η ^ 2 ≤ 1 := by
  by_cases hη : η ∈ (lowFrequencies s : Set Point)
  · rw [frequencyWeight_sq hη, geometricPartial_mul_gap hs.ne']
    exact sub_le_self _ (pow_nonneg (div_nonneg (sq_nonneg _) hs.le) _)
  · have h : s - frequencyEnergy η ≤ 0 := sub_nonpos.mpr (le_of_not_gt hη)
    rw [frequencyWeight, Real.sqrt_eq_zero_of_nonpos h, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    exact zero_le_one

end PlanarEigenvalueComparison
