module

public import PlanarEigenvalueComparison.FourierTail
import PlanarEigenvalueComparison.WeakTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The Fourier transform of the Dirichlet energy -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5
set_option maxHeartbeats 1700000

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

/-- The plane-wave vector at a frequency in Mathlib's Fourier convention. -/
def angularFrequency (η : Point) : Point := (2 * Real.pi) • η

/-- The energy of the corresponding plane wave. -/
def frequencyEnergy (η : Point) : ℝ := ‖angularFrequency η‖ ^ 2

theorem continuous_frequencyEnergy : Continuous frequencyEnergy := by
  have hc : Continuous (fun _ : Point => (2 * Real.pi : ℝ)) := continuous_const
  exact (hc.smul continuous_id).norm.pow 2

theorem fourierOfDomain_gradient {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    {u : H1 Ω} (hu : u ∈ H10 Ω) (i : Fin 2) (η : Point) :
    fourierOfDomain (H1.gradient Ω u i) η =
      (Complex.I * (angularFrequency η i : ℂ)) * fourierOfDomain (H1.value Ω u) η := by
  let K := angularFrequency η
  let e := planeWaveH1 hb K
  let c := Complex.I * (K i : ℂ)
  have hconj : (starRingEnd ℂ) c = -c := by
    dsimp [c]
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hgrad : H1.gradient Ω e i = c • H1.value Ω e := gradient_planeWaveH1 hb K i
  have hweak := weak_gradient_pairing_H10 hu e i
  have he : ⟪H1.value Ω e, H1.gradient Ω u i⟫_ℂ = -⟪H1.gradient Ω e i, H1.value Ω u⟫_ℂ := by
    calc
      _ = (starRingEnd ℂ) ⟪H1.gradient Ω u i, H1.value Ω e⟫_ℂ := (inner_conj_symm _ _).symm
      _ = (starRingEnd ℂ) (-⟪H1.value Ω u, H1.gradient Ω e i⟫_ℂ) := congrArg (starRingEnd ℂ) hweak
      _ = _ := by rw [map_neg, inner_conj_symm]
  rw [fourierOfDomain_eq_inner_planeWave hb (H1.gradient Ω u i) η,
    fourierOfDomain_eq_inner_planeWave hb (H1.value Ω u) η]
  change ⟪H1.value Ω e, H1.gradient Ω u i⟫_ℂ = c * ⟪H1.value Ω e, H1.value Ω u⟫_ℂ
  rw [he, hgrad, inner_smul_left, hconj, neg_mul, neg_neg]

private theorem sq_norm_fourierOfDomain_gradient {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    {u : H1 Ω} (hu : u ∈ H10 Ω) (i : Fin 2) (η : Point) :
    ‖fourierOfDomain (H1.gradient Ω u i) η‖ ^ 2 =
      (angularFrequency η i) ^ 2 * ‖fourierOfDomain (H1.value Ω u) η‖ ^ 2 := by
  rw [fourierOfDomain_gradient hb hu, norm_mul, norm_mul, Complex.norm_I, one_mul,
    mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem sum_sq_norm_fourierOfDomain_gradient {Ω : Opens Point}
    (hb : Bornology.IsBounded (Ω : Set Point)) {u : H1 Ω} (hu : u ∈ H10 Ω) (η : Point) :
    (∑ i : Fin 2, ‖fourierOfDomain (H1.gradient Ω u i) η‖ ^ 2) =
      frequencyEnergy η * ‖fourierOfDomain (H1.value Ω u) η‖ ^ 2 := by
  simp_rw [sq_norm_fourierOfDomain_gradient hb hu]
  rw [frequencyEnergy, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]

theorem integrable_frequencyEnergy_mul_sq_norm {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    {u : H1 Ω} (hu : u ∈ H10 Ω) :
    Integrable (fun η => frequencyEnergy η * ‖fourierOfDomain (H1.value Ω u) η‖ ^ 2) := by
  simp_rw [← sum_sq_norm_fourierOfDomain_gradient hb hu]
  apply integrable_finsetSum
  intro i _
  have hi := fourierOfDomain_memLp hb (H1.gradient Ω u i)
  exact (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi

theorem integral_frequencyEnergy_mul_sq_norm {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    {u : H1 Ω} (hu : u ∈ H10 Ω) :
    (∫ η, frequencyEnergy η * ‖fourierOfDomain (H1.value Ω u) η‖ ^ 2) = ‖H1.gradient Ω u‖ ^ 2 := by
  simp_rw [← sum_sq_norm_fourierOfDomain_gradient hb hu]
  rw [integral_finsetSum Finset.univ, PiLp.norm_sq_eq_of_L2]
  · exact Finset.sum_congr rfl fun i _ => integral_sq_norm_fourierOfDomain hb _
  · intro i _
    have hi := fourierOfDomain_memLp hb (H1.gradient Ω u i)
    exact (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi

/-- The real diagonal of the Dirichlet form in Fourier coordinates. -/
theorem helmholtzForm_diag_eq_frequency_integral {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    {u : H1 Ω} (hu : u ∈ H10 Ω) (s : ℝ) :
    (helmholtzForm Ω s u u).re =
      ∫ η, (frequencyEnergy η - s) * ‖fourierOfDomain (H1.value Ω u) η‖ ^ 2 := by
  let F := fun η => ‖fourierOfDomain (H1.value Ω u) η‖ ^ 2
  have hF := fourierOfDomain_memLp hb (H1.value Ω u)
  have hi : Integrable F := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hgrad := integrable_frequencyEnergy_mul_sq_norm hb hu
  simp_rw [sub_mul]
  rw [integral_sub hgrad (hi.const_mul _), integral_const_mul, integral_frequencyEnergy_mul_sq_norm hb hu,
    integral_sq_norm_fourierOfDomain hb]
  change (energy Ω u u - (s : ℂ) * mass Ω u u).re = _
  rw [energy_apply, mass_apply, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  change ((((‖H1.gradient Ω u‖ : ℝ) : ℂ) ^ 2) - (s : ℂ) * (((‖H1.value Ω u‖ : ℝ) : ℂ) ^ 2)).re = _
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]

/-- The open region of frequencies whose energy is below `s`. -/
def lowFrequencies (s : ℝ) : Opens Point :=
  ⟨{η | frequencyEnergy η < s}, isOpen_lt continuous_frequencyEnergy continuous_const⟩

/-- The weight that cancels the negative part of the shifted Fourier energy. -/
def frequencyWeight (s : ℝ) (η : Point) : ℝ := Real.sqrt (s - frequencyEnergy η)

theorem frequencyWeight_sq {s : ℝ} {η : Point} (hη : η ∈ (lowFrequencies s : Set Point)) :
    frequencyWeight s η ^ 2 = s - frequencyEnergy η := Real.sq_sqrt (sub_nonneg.mpr hη.le)

set_option maxHeartbeats 1500000 in
/-- Adding the low-frequency mass with weight `s - |K|²` leaves a strictly
positive weighted Fourier tail on every nonzero Dirichlet function. -/
theorem helmholtzForm_diag_add_lowFrequency_mass_pos {Ω : Opens Point}
    (hb : Bornology.IsBounded (Ω : Set Point)) {u : H1 Ω} (hu : u ∈ H10 Ω) (hu₀ : u ≠ 0) (s : ℝ) :
    0 < (helmholtzForm Ω s u u).re +
      ∫ η in (lowFrequencies s : Set Point), (s - frequencyEnergy η) * ‖fourierOfDomain (H1.value Ω u) η‖ ^ 2 := by
  let F := fun η => ‖fourierOfDomain (H1.value Ω u) η‖ ^ 2
  let G := fun η => (frequencyEnergy η - s) * F η
  let S : Set Point := lowFrequencies s
  let U : Set Point := {η | s < frequencyEnergy η}
  have hF := fourierOfDomain_memLp hb (H1.value Ω u)
  have hFi : Integrable F := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hGi : Integrable G := by
    have he : G = (fun η => frequencyEnergy η * F η) - fun η => s * F η := by
      funext η
      exact sub_mul _ _ _
    rw [he]
    exact (integrable_frequencyEnergy_mul_sq_norm hb hu).sub (hFi.const_mul s)
  have hS : MeasurableSet S := (lowFrequencies s).isOpen.measurableSet
  have hU : IsOpen U := isOpen_lt continuous_const continuous_frequencyEnergy
  have hUn : U.Nonempty := by
    have ha := norm_pos_iff.mpr (show (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Point) ≠ 0 from by simp)
    let e : Point := EuclideanSpace.single 0 1
    let a := Real.sqrt (max s 0) + 1
    have ha' : 0 < a := by positivity
    have hc : 0 < 2 * Real.pi := by positivity
    refine ⟨(a / ((2 * Real.pi) * ‖e‖)) • e, ?_⟩
    have hE : ‖e‖ ≠ 0 := ha.ne'
    have hnorm : ‖angularFrequency ((a / ((2 * Real.pi) * ‖e‖)) • e)‖ = a := by
      rw [angularFrequency, smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    change s < frequencyEnergy _
    rw [frequencyEnergy, hnorm]
    have hsq := Real.sq_sqrt (le_max_right s 0)
    dsimp only [a]
    nlinarith [Real.sqrt_nonneg (max s 0), le_max_left s 0]
  have he : (fun η => G η + S.indicator (fun x => -G x) η) = U.indicator G := by
    funext η
    rcases lt_trichotomy (frequencyEnergy η) s with h | h | h
    · have hη : η ∈ S := h
      have hη' : η ∉ U := fun hn => (lt_asymm h) hn
      simp [hη, hη']
    · have hη : η ∉ S := fun hn => (ne_of_lt hn) h
      have hη' : η ∉ U := fun hn => (ne_of_gt hn) h
      simp [hη, hη', G, h]
    · have hη : η ∉ S := fun hn => (lt_asymm h) hn
      exact by simp [hη, show η ∈ U from h]
  have hEq : (helmholtzForm Ω s u u).re + (∫ η in S, -G η) = ∫ η in U, G η := by
    rw [helmholtzForm_diag_eq_frequency_integral hb hu, ← integral_indicator hS]
    let X := S.indicator (fun η => -G η)
    have hX : Integrable X := hGi.neg.indicator hS
    change (∫ η, G η) + (∫ η, X η) = ∫ η in U, G η
    calc
      _ = ∫ η, G η + X η := (integral_add hGi hX).symm
      _ = _ := by rw [show (fun η => G η + X η) = U.indicator G from he, integral_indicator hU.measurableSet]
  have hpos : 0 < ∫ η in U, G η := by
    have hnonneg : 0 ≤ᵐ[volume.restrict U] G := (ae_restrict_mem hU.measurableSet).mono fun η hη =>
      mul_nonneg (sub_nonneg.mpr (show s < frequencyEnergy η from hη).le) (sq_nonneg _)
    by_contra! hn
    have hz := le_antisymm hn (integral_nonneg_of_ae hnonneg)
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hGi.integrableOn (s := U))).mp hz
    have hc : Continuous G := (continuous_frequencyEnergy.sub continuous_const).mul
      ((continuous_fourierOfDomain hb (H1.value Ω u)).norm.pow 2)
    have hzero := Measure.eqOn_open_of_ae_eq hae hU hc.continuousOn continuous_const.continuousOn
    have hzeroF : EqOn (fourierOfDomain (H1.value Ω u)) 0 U := by
      intro η hη
      have hh := hzero hη
      change (frequencyEnergy η - s) * ‖fourierOfDomain (H1.value Ω u) η‖ ^ 2 = 0 at hh
      have hf := (mul_eq_zero.mp hh).resolve_left (sub_pos.mpr (show s < frequencyEnergy η from hη)).ne'
      exact norm_eq_zero.mp (by by_contra hn; exact (pow_ne_zero 2 hn) hf)
    have huv := eq_zero_of_fourierOfDomain_eq_zero_on_open hb hU hUn hzeroF
    exact hu₀ (H1.value_injective Ω (by simpa using huv))
  rw [← hEq] at hpos
  simpa only [G, F, ← neg_mul, neg_sub] using hpos

end PlanarEigenvalueComparison
