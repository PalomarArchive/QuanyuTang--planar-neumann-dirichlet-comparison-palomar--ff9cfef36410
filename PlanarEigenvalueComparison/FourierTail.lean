module

public import PlanarEigenvalueComparison.Fourier
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Ring

/-! # The strict Fourier tail for functions supported in a bounded domain -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped FourierTransform InnerProductSpace Topology

namespace PlanarEigenvalueComparison

set_option maxHeartbeats 1400000 in
private theorem analyticOnNhd_integral_exp_affine {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b f : X → ℂ} (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) (hf : Integrable f μ)
    {A B : ℝ}
    (hbound : ∀ᵐ x ∂μ, ‖a x‖ ≤ A ∧ ‖b x‖ ≤ B) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∫ x, Complex.exp (a x + z * b x) * f x ∂μ) univ := by
  let F (z : ℂ) (x : X) := Complex.exp (a x + z * b x) * f x
  let G (z : ℂ) (x : X) := Complex.exp (a x + z * b x) * b x * f x
  have hF (z : ℂ) : AEStronglyMeasurable (F z) μ :=
    (Complex.continuous_exp.comp_aestronglyMeasurable (ha.add (hb.const_mul z))).mul hf.1
  apply DifferentiableOn.analyticOnNhd _ isOpen_univ
  apply Differentiable.differentiableOn
  intro z₀
  let C := Real.exp (A + (‖z₀‖ + 1) * B)
  have hExp (x : X) (hx : ‖a x‖ ≤ A ∧ ‖b x‖ ≤ B) {z : ℂ} (hz : z ∈ ball z₀ 1) :
      ‖Complex.exp (a x + z * b x)‖ ≤ C := by
    have hz₀ : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hz₁ : ‖z - z₀‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hz
      have h := (norm_sub_norm_le z z₀).trans hz₁.le
      exact (sub_le_iff_le_add.mp h).trans_eq (add_comm _ _)
    rw [Complex.norm_exp, Real.exp_le_exp]
    calc
      (a x + z * b x).re ≤ ‖a x + z * b x‖ := Complex.re_le_norm _
      _ ≤ ‖a x‖ + ‖z‖ * ‖b x‖ := by simpa only [norm_mul] using norm_add_le (a x) (z * b x)
      _ ≤ A + (‖z₀‖ + 1) * B := add_le_add hx.1 (mul_le_mul hz₀ hx.2 (norm_nonneg _) (by positivity))
  have hF₀ : Integrable (F z₀) μ := by
    apply (hf.norm.const_mul C).mono' (hF z₀)
    filter_upwards [hbound] with x hx
    rw [show F z₀ x = Complex.exp (a x + z₀ * b x) * f x from rfl, norm_mul]
    exact mul_le_mul_of_nonneg_right (hExp x hx (mem_ball_self zero_lt_one)) (norm_nonneg _)
  have hG : AEStronglyMeasurable (G z₀) μ :=
    ((Complex.continuous_exp.comp_aestronglyMeasurable (ha.add (hb.const_mul z₀))).mul hb).mul hf.1
  have hDbound : ∀ᵐ x ∂μ, ∀ z ∈ ball z₀ 1, ‖G z x‖ ≤ (C * B) * ‖f x‖ := by
    filter_upwards [hbound] with x hx z hz
    dsimp only [G]
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hExp x hx hz) hx.2 (norm_nonneg _) (Real.exp_pos _).le)
      (norm_nonneg _)
  have hD : ∀ᵐ x ∂μ, ∀ z ∈ ball z₀ 1, HasDerivAt (F · x) (G z x) z :=
    Eventually.of_forall fun x z _ => by
      have h := (((hasDerivAt_const z (a x)).add ((hasDerivAt_id z).mul_const (b x))).cexp).mul_const (f x)
      simpa [F, G, mul_comm (b x)] using h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds _ zero_lt_one)
    (Eventually.of_forall hF) hF₀ hG hDbound (hf.norm.const_mul (C * B)) hD).2.differentiableAt

/-- The Fourier integral restricted to any real line is real analytic. -/
theorem analyticOnNhd_fourierOfDomain_line {Ω : Opens Point} (hΩ : Bornology.IsBounded (Ω : Set Point))
    (u : L2 Ω) (η v : Point) :
    AnalyticOnNhd ℝ (fun t : ℝ => fourierOfDomain u (η + t • v)) univ := by
  let c := 2 * Real.pi
  have hc : 0 ≤ c := mul_nonneg (by norm_num) Real.pi_pos.le
  let phase (y x : Point) := (↑(-c * ⟪x, y⟫_ℝ) : ℂ) * Complex.I
  have hphase (y : Point) : Continuous (phase y) := by
    apply (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_id.inner continuous_const))).mul
    exact continuous_const
  obtain ⟨R, hR, hball⟩ := hΩ.subset_closedBall_lt 0 (0 : Point)
  have hnorm (y x : Point) (hx : x ∈ (Ω : Set Point)) : ‖phase y x‖ ≤ c * R * ‖y‖ := by
    have hx' : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hball hx
    dsimp only [phase]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_neg, abs_of_nonneg hc]
    calc
      c * |⟪x, y⟫_ℝ| ≤ c * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) hc
      _ ≤ c * (R * ‖y‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx' (norm_nonneg _)) hc
      _ = c * R * ‖y‖ := (mul_assoc _ _ _).symm
  have hU : Integrable (u : Point → ℂ) (volume.restrict (Ω : Set Point)) :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).mp (integrable_domain_indicator hΩ u)
  have han := analyticOnNhd_integral_exp_affine
    (hphase η).aestronglyMeasurable (hphase v).aestronglyMeasurable hU
    (A := c * R * ‖η‖) (B := c * R * ‖v‖)
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => ⟨hnorm η x hx, hnorm v x hx⟩)
  have he (t : ℝ) : (∫ x in (Ω : Set Point), Complex.exp (phase η x + (t : ℂ) * phase v x) * u x) =
      fourierOfDomain u (η + t • v) := by
    rw [fourierOfDomain, Real.fourier_eq']
    simp only [smul_eq_mul]
    let g (x : Point) := Complex.exp ((↑(-2 * Real.pi * ⟪x, η + t • v⟫_ℝ) : ℂ) * Complex.I)
    have hInd : (fun x => g x * (Ω : Set Point).indicator (u : Point → ℂ) x) =
        (Ω : Set Point).indicator (fun x => g x * u x) := by
      funext x
      by_cases hx : x ∈ (Ω : Set Point) <;> simp [hx]
    change _ = ∫ x, g x * (Ω : Set Point).indicator (u : Point → ℂ) x
    rw [hInd, integral_indicator Ω.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [g]
    congr 2
    rw [inner_add_right, real_inner_smul_right]
    dsimp [phase, c]
    push_cast
    ring
  intro t _
  have h := (han (t : ℂ) (mem_univ _)).restrictScalars.comp (Complex.ofRealCLM.analyticAt t)
  convert h using 1
  funext s
  exact (he s).symm

/-- Vanishing on an open set of frequencies forces a bounded-domain function to vanish. -/
theorem eq_zero_of_fourierOfDomain_eq_zero_on_open {Ω : Opens Point}
    (hb : Bornology.IsBounded (Ω : Set Point)) {u : L2 Ω} {U : Set Point} (hU : IsOpen U)
    (hne : U.Nonempty) (hu : EqOn (fourierOfDomain u) 0 U) : u = 0 := by
  obtain ⟨η₀, hη₀⟩ := hne
  apply eq_zero_of_fourierOfDomain_eq_zero hb
  intro η
  let v := η - η₀
  let f := fun t : ℝ => fourierOfDomain u (η₀ + t • v)
  have h : Continuous (fun t : ℝ => η₀ + t • v) := continuous_const.add (continuous_id.smul continuous_const)
  have hAt : ContinuousAt (fun t : ℝ => η₀ + t • v) 0 := h.continuousAt
  have hlocal : ∀ᶠ t : ℝ in 𝓝 0, η₀ + t • v ∈ U :=
    hAt (hU.mem_nhds (by simpa using hη₀))
  have he : f =ᶠ[𝓝 0] (fun _ => (0 : ℂ)) := hlocal.mono (fun _ ht => hu ht)
  have hzero := (analyticOnNhd_fourierOfDomain_line hb u η₀ v).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_univ (mem_univ (0 : ℝ)) he
  have h₁ := hzero (show (1 : ℝ) ∈ (univ : Set ℝ) from mem_univ _)
  change fourierOfDomain u (η₀ + (1 : ℝ) • v) = 0 at h₁
  have hη : η₀ + (1 : ℝ) • v = η := by simp [v]
  exact hη ▸ h₁

/-- The squared Hilbert norm of an `L²` function is its squared-norm integral. -/
theorem integral_sq_norm_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X} (u : Lp ℂ 2 μ) :
    (∫ x, ‖u x‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  apply Complex.ofReal_injective
  calc
    _ = ∫ x, ((‖u x‖ ^ 2 : ℝ) : ℂ) ∂μ := integral_complex_ofReal.symm
    _ = ⟪u, u⟫_ℂ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => (Complex.ofReal_pow _ _).trans (inner_self_eq_norm_sq_to_K (u x)).symm
    _ = _ := (inner_self_eq_norm_sq_to_K u).trans (Complex.ofReal_pow _ _).symm

theorem fourierOfDomain_memLp {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    (u : L2 Ω) : MemLp (fourierOfDomain u) 2 volume := by
  let f := (Ω : Set Point).indicator (u : Point → ℂ)
  let u₀ := (memLp_domain_indicator u).toLp f
  have hu₀ : (u₀ : Point → ℂ) =ᵐ[(volume : Measure Point)] f := (memLp_domain_indicator u).coeFn_toLp
  have hi := (integrable_domain_indicator hb u).congr hu₀.symm
  have ha : 𝓕 (u₀ : Point → ℂ) =ᵐ[(volume : Measure Point)] fourierOfDomain u :=
    Eventually.of_forall (Real.fourier_congr_ae hu₀)
  have he := (fourierLp_ae_eq_fourier_integral u₀ hi).trans ha
  have hLp : MemLp ((𝓕 u₀ : Lp ℂ 2 volume) : Point → ℂ) 2 volume := Lp.memLp (𝓕 u₀ : Lp ℂ 2 volume)
  exact (memLp_congr_ae he).mp hLp

theorem integral_sq_norm_fourierOfDomain {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    (u : L2 Ω) : (∫ η, ‖fourierOfDomain u η‖ ^ 2) = ‖u‖ ^ 2 := by
  let f := (Ω : Set Point).indicator (u : Point → ℂ)
  let u₀ := (memLp_domain_indicator u).toLp f
  have hu₀ : (u₀ : Point → ℂ) =ᵐ[(volume : Measure Point)] f := (memLp_domain_indicator u).coeFn_toLp
  have hi := (integrable_domain_indicator hb u).congr hu₀.symm
  have ha : 𝓕 (u₀ : Point → ℂ) =ᵐ[(volume : Measure Point)] fourierOfDomain u :=
    Eventually.of_forall (Real.fourier_congr_ae hu₀)
  have he := (fourierLp_ae_eq_fourier_integral u₀ hi).trans ha
  have hnorm : ‖u₀‖ = ‖u‖ := by
    rw [show u₀ = (memLp_domain_indicator u).toLp f from rfl, Lp.norm_toLp,
      eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet, Lp.norm_def]
  calc
    (∫ η, ‖fourierOfDomain u η‖ ^ 2) = ∫ η, ‖(𝓕 u₀ : Lp ℂ 2 volume) η‖ ^ 2 :=
      integral_congr_ae (he.symm.mono fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
    _ = ‖(𝓕 u₀ : Lp ℂ 2 volume)‖ ^ 2 := integral_sq_norm_L2 _
    _ = ‖u‖ ^ 2 := by rw [Lp.norm_fourier_eq, hnorm]

set_option maxHeartbeats 1100000 in
/-- Restricting the Fourier transform of a nonzero function on a bounded
domain to any bounded frequency region loses strictly positive `L²` mass. -/
theorem integral_sq_norm_fourierOfDomain_restrict_lt {Ω : Opens Point}
    (hb : Bornology.IsBounded (Ω : Set Point)) {u : L2 Ω} (hu : u ≠ 0) {S : Set Point}
    (hS : MeasurableSet S) (hSb : Bornology.IsBounded S) :
    (∫ η in S, ‖fourierOfDomain u η‖ ^ 2) < ‖u‖ ^ 2 := by
  let F := fun η => ‖fourierOfDomain u η‖ ^ 2
  have hF : Continuous F := (continuous_fourierOfDomain hb u).norm.pow 2
  have hFi : Integrable F := (memLp_two_iff_integrable_sq_norm
    (fourierOfDomain_memLp hb u).aestronglyMeasurable).mp (fourierOfDomain_memLp hb u)
  have hE : IsOpen (closure S)ᶜ := isClosed_closure.isOpen_compl
  have hEn : (closure S)ᶜ.Nonempty := by
    apply Set.nonempty_compl.mpr
    intro heq
    have hB := hSb.isCompact_closure.isBounded
    rw [heq] at hB
    exact NormedSpace.unbounded_univ ℝ Point hB
  have hpos : 0 < ∫ η in Sᶜ, F η := by
    by_contra! hn
    have h0 : ∫ η in Sᶜ, F η = 0 := le_antisymm hn (integral_nonneg fun _ => sq_nonneg _)
    have hae : F =ᵐ[volume.restrict Sᶜ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
        (hFi.integrableOn (s := Sᶜ))).mp h0
    have hsub : (closure S)ᶜ ⊆ Sᶜ := compl_subset_compl.mpr subset_closure
    have heq := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hsub hae)
      hE hF.continuousOn continuous_const.continuousOn
    apply hu (eq_zero_of_fourierOfDomain_eq_zero_on_open hb hE hEn ?_)
    intro η hη
    have h := heq hη
    change ‖fourierOfDomain u η‖ ^ 2 = 0 at h
    exact norm_eq_zero.mp (by by_contra hn; exact (pow_ne_zero 2 hn) h)
  have htotal : ∫ η, F η = ‖u‖ ^ 2 := integral_sq_norm_fourierOfDomain hb u
  have hadd := integral_add_compl hS hFi
  linarith

end PlanarEigenvalueComparison
