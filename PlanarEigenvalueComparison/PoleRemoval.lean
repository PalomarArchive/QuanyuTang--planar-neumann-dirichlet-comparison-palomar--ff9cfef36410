module

public import PlanarEigenvalueComparison.Domain
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The frequency region and the analytic step of pole removal -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace PlanarEigenvalueComparison

/-- Frequencies strictly below the sphere at energy `s`. -/
def frequencyDisk (s : ℝ) : Set Point := {K | ‖K‖ ^ 2 < s}

/-- The reference frequency on the first coordinate axis. -/
def seedFrequency (κ : ℝ) : Point := EuclideanSpace.single 0 κ

theorem isOpen_frequencyDisk (s : ℝ) : IsOpen (frequencyDisk s) :=
  isOpen_lt (continuous_norm.pow 2) continuous_const

private theorem norm_seedFrequency (κ : ℝ) : ‖seedFrequency κ‖ = |κ| := by
  simp [seedFrequency, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

/-- Every neighborhood of `(κ, 0)` meets the disk in a nonempty open set
on which the spectral gap exceeds `γ (κ - Kₓ)²`. -/
theorem exists_open_frequency_region {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 ≤ γ)
    {V : Set Point} (hV : V ∈ 𝓝 (seedFrequency κ)) :
    ∃ U : Set Point, IsOpen U ∧ U.Nonempty ∧ U ⊆ V ∩ frequencyDisk (κ ^ 2) ∧
      ∀ K ∈ U, γ * (κ - K 0) ^ 2 < κ ^ 2 - ‖K‖ ^ 2 := by
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  have hden : 0 < 1 + γ := by linarith
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℝ, 0 < a ∧ a < min r (2 * κ / (1 + γ)) :=
    exists_between (lt_min hr (div_pos (by positivity) hden))
  have har : a < r := ha'.trans_le (min_le_left _ _)
  have haκ : a * (1 + γ) < 2 * κ :=
    (lt_div_iff₀ hden).mp (ha'.trans_le (min_le_right _ _))
  let U := Metric.ball (seedFrequency κ) r ∩
    {K : Point | γ * (κ - K 0) ^ 2 < κ ^ 2 - ‖K‖ ^ 2}
  refine ⟨U, Metric.isOpen_ball.inter (isOpen_lt ?_ ?_), ?_, ?_, fun _ hK => hK.2⟩
  · have hcoord : Continuous (fun K : Point => K 0) :=
      (PiLp.proj 2 _ (0 : Fin 2) : Point →L[ℝ] ℝ).continuous
    exact continuous_const.mul ((continuous_const.sub hcoord).pow 2)
  · exact continuous_const.sub (continuous_norm.pow 2)
  · refine ⟨seedFrequency (κ - a), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show seedFrequency (κ - a) - seedFrequency κ =
          seedFrequency (-a) by
        ext i
        fin_cases i <;> simp [seedFrequency, EuclideanSpace.single]]
      rw [norm_seedFrequency, abs_neg, abs_of_pos ha]
      exact har
    · change γ * (κ - seedFrequency (κ - a) 0) ^ 2 < κ ^ 2 - ‖seedFrequency (κ - a)‖ ^ 2
      rw [norm_seedFrequency, sq_abs]
      simp only [seedFrequency, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, sub_sub_cancel]
      nlinarith [mul_pos ha (sub_pos.mpr haκ)]
  · intro K hK
    refine ⟨hrV hK.1, ?_⟩
    have hnonneg : 0 ≤ γ * (κ - K 0) ^ 2 := mul_nonneg hγ (sq_nonneg _)
    exact sub_pos.mp (hnonneg.trans_lt hK.2)

/-- The residue identity forces the Dirichlet residue to vanish on the strict-gap region. -/
theorem residue_eq_zero_of_gap {D N : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup N] [NormedSpace ℂ N]
    (T_D : D →L[ℂ] D) (T_N : D →L[ℂ] N) {a : D} {η t gap : ℝ}
    (hgap : ‖T_N‖ ^ 2 * η ^ 2 < gap)
    (hres : ‖(η : ℂ) • T_D a + (Complex.I * (t : ℂ)) • a‖ ^ 2 + gap * ‖a‖ ^ 2 =
      η ^ 2 * ‖T_N a‖ ^ 2) : a = 0 := by
  by_contra ha
  have hs : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.mpr ha) _
  have hbound : ‖T_N a‖ ^ 2 ≤ ‖T_N‖ ^ 2 * ‖a‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T_N.le_opNorm a) _
  have h₁ : gap * ‖a‖ ^ 2 ≤ η ^ 2 * ‖T_N a‖ ^ 2 :=
    hres ▸ le_add_of_nonneg_left (sq_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_left hbound (sq_nonneg η)
  have h₃ := mul_lt_mul_of_pos_right hgap hs
  exact (not_lt_of_ge (h₁.trans h₂)) (by simpa only [mul_assoc, mul_left_comm] using h₃)

/-- An analytic map on the plane that vanishes on a nonempty open set is identically zero. -/
theorem eq_zero_of_analyticOnNhd_of_nonempty_open {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Point → F} (hf : AnalyticOnNhd ℝ f univ)
    {U : Set Point} (hU : IsOpen U) (hUn : U.Nonempty) (hzero : EqOn f 0 U) : f = 0 := by
  obtain ⟨x, hx⟩ := hUn
  have he : f =ᶠ[𝓝 x] 0 := Filter.mem_of_superset (hU.mem_nhds hx) fun _ hy => hzero hy
  exact funext fun y => hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ x) he (mem_univ y)

/-- The nonzero locus of a nonzero analytic function on the plane is open and dense. -/
theorem isOpen_dense_nonzero_of_analyticOnNhd {f : Point → ℂ}
    (hf : AnalyticOnNhd ℝ f univ) (hf₀ : f ≠ 0) :
    IsOpen {K | f K ≠ 0} ∧ Dense {K | f K ≠ 0} := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x (mem_univ x)).continuousAt
  refine ⟨(isClosed_eq hc continuous_const).isOpen_compl, ?_⟩
  rw [dense_iff_inter_open]
  intro U hU hUn
  by_contra h
  apply hf₀ (eq_zero_of_analyticOnNhd_of_nonempty_open hf hU hUn ?_)
  intro x hx
  exact not_not.mp (fun hx₀ => h ⟨x, hx, hx₀⟩)

end PlanarEigenvalueComparison
