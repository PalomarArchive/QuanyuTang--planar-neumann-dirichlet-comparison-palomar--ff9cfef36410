module

public import PlanarEigenvalueComparison.FourierContinuity
public import PlanarEigenvalueComparison.FourierEnergy
public import PlanarEigenvalueComparison.FourierGradient
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The Fourier symbol of the planar stream function -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped FourierTransform InnerProductSpace Topology

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

set_option maxHeartbeats 1400000 in
theorem fourier_dot_eq_zero_of_normal_orthogonal (hb : Bornology.IsBounded (Ω : Set Point))
    {W : GradientL2 Ω} (hW : ∀ v : H1 Ω, ⟪H1.gradient Ω v, W⟫_ℂ = 0) (η : Point) :
    (angularFrequency η 0 : ℂ) * fourierOfDomain (W 0) η +
      (angularFrequency η 1 : ℂ) * fourierOfDomain (W 1) η = 0 := by
  let K := angularFrequency η
  let e := planeWaveH1 hb K
  have hinner (i : Fin 2) : ⟪H1.gradient Ω e i, W i⟫_ℂ =
      -Complex.I * ((K i : ℂ) * fourierOfDomain (W i) η) := by
    have hgrad := gradient_planeWaveH1 hb K i
    rw [hgrad, inner_smul_left, fourierOfDomain_eq_inner_planeWave hb (W i) η]
    change (starRingEnd ℂ) (Complex.I * (K i : ℂ)) * ⟪H1.value Ω e, W i⟫_ℂ = _
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal, mul_assoc]
    simp only [e, K, angularFrequency]
  have h := hW e
  rw [PiLp.inner_apply, Fin.sum_univ_two, hinner 0, hinner 1, ← mul_add] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

private theorem fourier_coordinate_at_zero (hb : Bornology.IsBounded (Ω : Set Point))
    {W : GradientL2 Ω} (hdot : ∀ η,
      (angularFrequency η 0 : ℂ) * fourierOfDomain (W 0) η +
        (angularFrequency η 1 : ℂ) * fourierOfDomain (W 1) η = 0) (i : Fin 2) :
    fourierOfDomain (W i) 0 = 0 := by
  let e : Point := EuclideanSpace.single i 1
  let C := {t : ℝ | fourierOfDomain (W i) (t • e) = 0}
  have hC : IsClosed C := isClosed_eq ((continuous_fourierOfDomain hb (W i)).comp
    (continuous_id.smul continuous_const)) continuous_const
  have hsub : ({0} : Set ℝ)ᶜ ⊆ C := by
    intro t ht
    have ht' : t ≠ 0 := fun h => ht (by simp [h])
    have hp : (2 * Real.pi * t : ℝ) ≠ 0 := mul_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0) ht'
    have hc (j : Fin 2) : angularFrequency (t • e) j = if j = i then 2 * Real.pi * t else 0 := by
      by_cases hji : j = i <;>
        simp [angularFrequency, e, smul_smul, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, hji]
    have h := hdot (t • e)
    rw [hc 0, hc 1] at h
    change fourierOfDomain (W i) (t • e) = 0
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with rfl | rfl
    · rw [if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0), Complex.ofReal_zero, zero_mul, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hp)
    · rw [if_neg (by decide : (0 : Fin 2) ≠ 1), if_pos rfl, Complex.ofReal_zero, zero_mul, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hp)
  have hz : (0 : ℝ) ∈ closure (({0} : Set ℝ)ᶜ) := by
    rw [closure_compl, interior_singleton, compl_empty]
    trivial
  have h := closure_minimal hsub hC hz
  change fourierOfDomain (W i) ((0 : ℝ) • e) = 0 at h
  simpa only [zero_smul] using h

/-- The scalar Fourier density whose rotated gradient has the prescribed
Fourier components. At the origin the division uses the total inverse. -/
def streamFourierDensity (W : GradientL2 Ω) (η : Point) : ℂ :=
  -Complex.I * ((angularFrequency η 1 : ℂ) * fourierOfDomain (W 0) η -
    (angularFrequency η 0 : ℂ) * fourierOfDomain (W 1) η) / (frequencyEnergy η : ℂ)

set_option maxHeartbeats 1000000 in
theorem streamFourierDensity_symbol (hb : Bornology.IsBounded (Ω : Set Point)) {W : GradientL2 Ω}
    (hW : ∀ v : H1 Ω, ⟪H1.gradient Ω v, W⟫_ℂ = 0) (η : Point) :
    (Complex.I * (angularFrequency η 0 : ℂ)) * streamFourierDensity W η = -fourierOfDomain (W 1) η ∧
    (Complex.I * (angularFrequency η 1 : ℂ)) * streamFourierDensity W η = fourierOfDomain (W 0) η := by
  have hdot := fourier_dot_eq_zero_of_normal_orthogonal hb hW
  by_cases hη : η = 0
  · subst η
    rw [fourier_coordinate_at_zero hb hdot 0, fourier_coordinate_at_zero hb hdot 1]
    simp [angularFrequency]
  let a : ℂ := angularFrequency η 0
  let b : ℂ := angularFrequency η 1
  let p := fourierOfDomain (W 0) η
  let q := fourierOfDomain (W 1) η
  have hden : (frequencyEnergy η : ℂ) = a ^ 2 + b ^ 2 := by
    rw [frequencyEnergy, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Complex.ofReal_add,
      Complex.ofReal_pow, Complex.ofReal_pow]
  have hK : angularFrequency η ≠ 0 := smul_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0) hη
  have hn : a ^ 2 + b ^ 2 ≠ 0 := by
    rw [← hden]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hK))
  have he : streamFourierDensity W η = -Complex.I * (b * p - a * q) / (a ^ 2 + b ^ 2) := by
    rw [streamFourierDensity, hden]
  have h : a * p + b * q = 0 := hdot η
  change Complex.I * a * streamFourierDensity W η = -q ∧
    Complex.I * b * streamFourierDensity W η = p
  rw [he]
  constructor
  · field_simp
    linear_combination b * h - (a * (b * p - a * q)) * (Complex.I_mul_I)
  · field_simp
    linear_combination -a * h - (b * (b * p - a * q)) * (Complex.I_mul_I)

private theorem norm_streamFourierDensity_le (W : GradientL2 Ω) (η : Point) (hη : angularFrequency η ≠ 0) :
    ‖streamFourierDensity W η‖ ≤
      (‖fourierOfDomain (W 0) η‖ + ‖fourierOfDomain (W 1) η‖) / ‖angularFrequency η‖ := by
  let K := angularFrequency η
  let p := fourierOfDomain (W 0) η
  let q := fourierOfDomain (W 1) η
  have hK : 0 < ‖K‖ := norm_pos_iff.mpr hη
  have hcoord (i : Fin 2) : ‖(K i : ℂ)‖ ≤ ‖K‖ := by
    rw [Complex.norm_real]
    exact PiLp.norm_apply_le K i
  change ‖-Complex.I * ((K 1 : ℂ) * p - (K 0 : ℂ) * q) / ((‖K‖ ^ 2 : ℝ) : ℂ)‖ ≤ _
  rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (‖K‖ * (‖p‖ + ‖q‖)) / ‖K‖ ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith [norm_sub_le ((K 1 : ℂ) * p) ((K 0 : ℂ) * q),
        mul_le_mul_of_nonneg_right (hcoord 1) (norm_nonneg p),
        mul_le_mul_of_nonneg_right (hcoord 0) (norm_nonneg q),
        norm_mul (K 1 : ℂ) p, norm_mul (K 0 : ℂ) q]
    _ = _ := by
      change (‖K‖ * (‖p‖ + ‖q‖)) / ‖K‖ ^ 2 = (‖p‖ + ‖q‖) / ‖K‖
      field_simp [hK.ne'] <;> ring

set_option maxHeartbeats 1600000 in
theorem memLp_streamFourierDensity (hb : Bornology.IsBounded (Ω : Set Point)) {W : GradientL2 Ω}
    (hW : ∀ v : H1 Ω, ⟪H1.gradient Ω v, W⟫_ℂ = 0) : MemLp (streamFourierDensity W) 2 volume := by
  have hdot := fourier_dot_eq_zero_of_normal_orthogonal hb hW
  obtain ⟨C₁, hC₁, h₁⟩ := exists_fourierOfDomain_lipschitz_bound hb (W 0)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_fourierOfDomain_lipschitz_bound hb (W 1)
  let c := 2 * Real.pi
  have hc : 0 < c := by positivity
  let S := ball (0 : Point) c⁻¹
  let K := (C₁ + C₂) / c
  let M (η : Point) := ‖fourierOfDomain (W 0) η‖ + ‖fourierOfDomain (W 1) η‖
  let G := M + S.indicator (fun _ => K)
  have hMem : MemLp G 2 volume := by
    have hm : MemLp M 2 volume := ((fourierOfDomain_memLp hb (W 0)).norm).add (fourierOfDomain_memLp hb (W 1)).norm
    have hk : MemLp (S.indicator fun _ => K) 2 volume :=
      memLp_indicator_const 2 isOpen_ball.measurableSet.nullMeasurableSet K (Or.inr measure_ball_lt_top.ne)
    exact hm.add hk
  have hmeas : Measurable (streamFourierDensity W) := by
    have h (i : Fin 2) : Continuous (fun η => (angularFrequency η i : ℂ)) :=
      Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).comp (continuous_id.const_smul c))
    exact ((measurable_const.mul (((h 1).measurable.mul (continuous_fourierOfDomain hb (W 0)).measurable).sub
      ((h 0).measurable.mul (continuous_fourierOfDomain hb (W 1)).measurable))).div
      (Complex.continuous_ofReal.comp continuous_frequencyEnergy).measurable)
  apply hMem.of_le hmeas.aestronglyMeasurable
  filter_upwards with η
  have hM : 0 ≤ M η := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hK : 0 ≤ K := by positivity
  have hScale : ‖angularFrequency η‖ = c * ‖η‖ := by rw [angularFrequency, norm_smul, Real.norm_of_nonneg hc.le]
  by_cases hη : η = 0
  · subst η
    simp [streamFourierDensity, frequencyEnergy, angularFrequency]
  have hKη : angularFrequency η ≠ 0 := smul_ne_zero hc.ne' hη
  have hN := norm_streamFourierDensity_le W η hKη
  by_cases hηS : η ∈ S
  · have hg : G η = M η + K := by simp [G, hηS]
    have h₁η := h₁ η 0
    have h₂η := h₂ η 0
    rw [fourier_coordinate_at_zero hb hdot 0, sub_zero, sub_zero] at h₁η
    rw [fourier_coordinate_at_zero hb hdot 1, sub_zero, sub_zero] at h₂η
    rw [hg, Real.norm_of_nonneg (add_nonneg hM hK)]
    refine hN.trans ?_
    rw [hScale]
    apply (div_le_iff₀ (mul_pos hc (norm_pos_iff.mpr hη))).mpr
    have hm : M η ≤ (C₁ + C₂) * ‖η‖ := by simpa only [add_mul] using add_le_add h₁η h₂η
    have he : (C₁ + C₂) * ‖η‖ = K * (c * ‖η‖) := by dsimp [K]; field_simp
    rw [he] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM) (by positivity))
  · have hg : G η = M η := by simp [G, hηS]
    have hnorm : c⁻¹ ≤ ‖η‖ := by simpa only [S, mem_ball, dist_zero_right, not_lt] using hηS
    have hkη : 1 ≤ ‖angularFrequency η‖ := by
      rw [hScale, ← mul_inv_cancel₀ hc.ne']
      exact mul_le_mul_of_nonneg_left hnorm hc.le
    rw [hg, Real.norm_of_nonneg hM]
    exact hN.trans (div_le_self hM hkη)

private def planeZeroExtension (u : L2 Ω) : PlaneL2 :=
  (memLp_domain_indicator u).toLp ((Ω : Set Point).indicator (u : Point → ℂ))

private theorem planeZeroExtension_ae (u : L2 Ω) :
    planeZeroExtension u =ᵐ[volume] (Ω : Set Point).indicator (u : Point → ℂ) :=
  (memLp_domain_indicator u).coeFn_toLp

private theorem fourier_planeZeroExtension_ae (hb : Bornology.IsBounded (Ω : Set Point)) (u : L2 Ω) :
    (𝓕 (planeZeroExtension u) : PlaneL2) =ᵐ[volume] fourierOfDomain u := by
  have he := planeZeroExtension_ae u
  have hi := (integrable_domain_indicator hb u).congr he.symm
  exact (fourierLp_ae_eq_fourier_integral _ hi).trans (Eventually.of_forall (Real.fourier_congr_ae he))

set_option maxHeartbeats 2100000 in
/-- A vector field orthogonal to all gradients on a bounded domain has a
global Sobolev stream function after extension by zero. -/
theorem exists_global_stream_of_normal_orthogonal (hb : Bornology.IsBounded (Ω : Set Point))
    {W : GradientL2 Ω} (hW : ∀ v : H1 Ω, ⟪H1.gradient Ω v, W⟫_ℂ = 0) :
    ∃ ψ : H1 (⊤ : Opens Point),
      H1.gradient ⊤ ψ 0 =ᵐ[volume.restrict ((⊤ : Opens Point) : Set Point)]
        (fun x => -((Ω : Set Point).indicator (W 1 : Point → ℂ) x)) ∧
      H1.gradient ⊤ ψ 1 =ᵐ[volume.restrict ((⊤ : Opens Point) : Set Point)]
        (Ω : Set Point).indicator (W 0 : Point → ℂ) := by
  have hDensity := memLp_streamFourierDensity hb hW
  let f := hDensity.toLp (streamFourierDensity W)
  let u : PlaneL2 := 𝓕⁻ f
  let g (i : Fin 2) : PlaneL2 := if i = 0 then -planeZeroExtension (W 1) else planeZeroExtension (W 0)
  have hFourierU : (𝓕 u : PlaneL2) = f := FourierTransform.fourier_fourierInv_eq f
  have hu : (𝓕 u : PlaneL2) =ᵐ[volume] streamFourierDensity W := hFourierU.symm ▸ hDensity.coeFn_toLp
  have h (i : Fin 2) : (𝓕 (g i) : PlaneL2) =ᵐ[volume] fun η =>
      (Complex.I * (angularFrequency η i : ℂ)) * (𝓕 u : PlaneL2) η := by
    have h0 : (𝓕 (g 0) : PlaneL2) = -(𝓕 (planeZeroExtension (W 1)) : PlaneL2) := by simp [g]
    have h1 : (𝓕 (g 1) : PlaneL2) = (𝓕 (planeZeroExtension (W 0)) : PlaneL2) := by simp [g]
    fin_cases i
    · change (𝓕 (g 0) : PlaneL2) =ᵐ[volume] fun η =>
        (Complex.I * (angularFrequency η 0 : ℂ)) * (𝓕 u : PlaneL2) η
      rw [h0]
      filter_upwards [hu, fourier_planeZeroExtension_ae hb (W 1), Lp.coeFn_neg (𝓕 (planeZeroExtension (W 1)))]
        with η hη hq hn
      simp only [hn, Pi.neg_apply, hq, hη]
      exact (streamFourierDensity_symbol hb hW η).1.symm
    · change (𝓕 (g 1) : PlaneL2) =ᵐ[volume] fun η =>
        (Complex.I * (angularFrequency η 1 : ℂ)) * (𝓕 u : PlaneL2) η
      rw [h1]
      filter_upwards [hu, fourier_planeZeroExtension_ae hb (W 0)] with η hη hp
      rw [hp, hη]
      exact (streamFourierDensity_symbol hb hW η).2.symm
  obtain ⟨ψ, _, hg⟩ := exists_H1_of_fourierGradient u g h
  refine ⟨ψ, ?_, ?_⟩
  · refine (hg 0).trans ?_
    have hg₀ : g 0 = -planeZeroExtension (W 1) := by simp [g]
    rw [hg₀]
    apply ae_restrict_of_ae
    filter_upwards [planeZeroExtension_ae (W 1), Lp.coeFn_neg (planeZeroExtension (W 1))] with x hx hn
    rw [hn, Pi.neg_apply, hx]
  · refine (hg 1).trans ?_
    have hg₁ : g 1 = planeZeroExtension (W 0) := by simp [g]
    rw [hg₁]
    exact ae_restrict_of_ae (planeZeroExtension_ae _)

end PlanarEigenvalueComparison
