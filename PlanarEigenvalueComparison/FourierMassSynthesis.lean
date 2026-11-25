module

public import PlanarEigenvalueComparison.FourierMassFeature
public import PlanarEigenvalueComparison.FourierSynthesis
public import PlanarEigenvalueComparison.SupportedSynthesis
import Mathlib.Tactic.Ring

/-! # The mass contribution of a synthesized Fourier amplitude -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point} {s : ℝ}

/-- The amplitude including the square root of the frequency gap. -/
def testAmplitude (φ : 𝓓(lowFrequencies s, ℂ)) (η : Point) : ℂ := (frequencyWeight s η : ℂ) * φ η

theorem continuous_testAmplitude (φ : 𝓓(lowFrequencies s, ℂ)) : Continuous (testAmplitude φ) :=
  (Complex.continuous_ofReal.comp (continuous_frequencyWeight s)).mul φ.continuous

theorem hasCompactSupport_testAmplitude (φ : 𝓓(lowFrequencies s, ℂ)) : HasCompactSupport (testAmplitude φ) :=
  φ.hasCompactSupport.mul_left

theorem tsupport_testAmplitude_subset (φ : 𝓓(lowFrequencies s, ℂ)) :
    tsupport (testAmplitude φ) ⊆ (lowFrequencies s : Set Point) :=
  (tsupport_mul_subset_right (f := fun η => (frequencyWeight s η : ℂ)) (g := (φ : Point → ℂ))).trans φ.tsupport_subset

/-- Integrate the geometric mass feature against a weighted smooth amplitude. -/
def fourierMassSynthesis (hb : Bornology.IsBounded (Ω : Set Point)) (hs : 0 < s)
    (φ : 𝓓(lowFrequencies s, ℂ)) : FourierMassSpace Ω :=
  ∫ η, supportedSynthesisIntegrand (fourierMassFeature hb hs) (testAmplitude φ) η

set_option maxHeartbeats 1400000 in
private theorem fourierMassSynthesis_apply (hb : Bornology.IsBounded (Ω : Set Point)) (hs : 0 < s)
    (φ : 𝓓(lowFrequencies s, ℂ)) (r : ℕ) (α : Fin r → Fin 2) : fourierMassSynthesis hb hs φ r α =
    (Real.sqrt (s⁻¹ ^ (r + 1)) : ℂ) •
      fourierSynthesis hb (fun η => (frequencyMonomial α η : ℂ) * testAmplitude φ η) := by
  let F := (PiLp.proj 2 (fun _ : Fin r → Fin 2 => L2 Ω) α).comp
    (lp.evalCLM ℂ (FourierMassDegree Ω) 2 r)
  have hI := integrable_supportedSynthesisIntegrand (continuous_fourierMassFeature hb hs)
    (continuous_testAmplitude φ) (hasCompactSupport_testAmplitude φ) (tsupport_testAmplitude_subset φ)
  change F (∫ η, supportedSynthesisIntegrand (fourierMassFeature hb hs) (testAmplitude φ) η) = _
  rw [← F.integral_comp_comm hI, fourierSynthesis, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with η
  by_cases hη : η ∈ (lowFrequencies s : Set Point)
  · rw [supportedSynthesisIntegrand, dif_pos hη, map_smul]
    have hF : F (fourierMassFeature hb hs ⟨η, hη⟩) =
        ((Real.sqrt (s⁻¹ ^ (r + 1)) * frequencyMonomial α η : ℝ) : ℂ) •
          H1.value Ω (planeWaveH1 hb (angularFrequency η)) := by
      change fourierMassFeature hb hs ⟨η, hη⟩ r α = _
      rw [fourierMassFeature_apply]
      exact fourierMassDegree_apply hb s η r α
    rw [hF, Complex.ofReal_mul, smul_smul, smul_smul]
    congr 1
    ring
  · have hz : testAmplitude φ η = 0 := by simp [testAmplitude, φ.zero_on_compl hη]
    simp [supportedSynthesisIntegrand, hη, hz]

private theorem hasCompactSupport_norm_sq {f : Point → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport ((fun η => ‖f η‖) ^ (2 : ℕ)) := by
  rw [pow_two]
  exact hf.norm.mul_left

set_option maxHeartbeats 750000 in
private theorem integrable_frequencyMonomial_sq (φ : 𝓓(lowFrequencies s, ℂ)) {r : ℕ} (α : Fin r → Fin 2) :
    Integrable (fun η => frequencyMonomial α η ^ 2 * ‖testAmplitude φ η‖ ^ 2) := by
  have hc := continuous_testAmplitude φ
  have hcs := hasCompactSupport_norm_sq (hasCompactSupport_testAmplitude φ)
  exact (((continuous_frequencyMonomial α).pow 2).mul (hc.norm.pow 2)).integrable_of_hasCompactSupport hcs.mul_left

set_option maxHeartbeats 1600000 in
private theorem norm_sq_fourierMassDegreeSynthesis_le (hb : Bornology.IsBounded (Ω : Set Point)) (hs : 0 < s)
    (φ : 𝓓(lowFrequencies s, ℂ)) (r : ℕ) : ‖fourierMassSynthesis hb hs φ r‖ ^ 2 ≤
      ∫ η, s⁻¹ ^ (r + 1) * frequencyEnergy η ^ r * ‖testAmplitude φ η‖ ^ 2 := by
  let a := testAmplitude φ
  let c := s⁻¹ ^ (r + 1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hbound (α : Fin r → Fin 2) : ‖fourierMassSynthesis hb hs φ r α‖ ^ 2 ≤
      c * ∫ η, frequencyMonomial α η ^ 2 * ‖a η‖ ^ 2 := by
    let mon (η : Point) : ℂ := (frequencyMonomial α η : ℂ) * a η
    have hm : Continuous mon := (Complex.continuous_ofReal.comp (continuous_frequencyMonomial α)).mul
      (continuous_testAmplitude φ)
    have hmc : HasCompactSupport mon := (hasCompactSupport_testAmplitude φ).mul_left
    have ht := norm_fourierSynthesis_le hb hm hmc
    rw [fourierMassSynthesis_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hc]
    apply mul_le_mul_of_nonneg_left _ hc
    refine ht.trans_eq (integral_congr_ae (Eventually.of_forall fun η => ?_))
    simp only [mon, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum (fun α _ => hbound α)).trans_eq ?_
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun α _ => integrable_frequencyMonomial_sq φ α), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with η
  rw [← Finset.sum_mul, sum_frequencyMonomial_sq]
  exact (mul_assoc _ _ _).symm

set_option maxHeartbeats 1800000 in
/-- Plancherel and the finite geometric sums bound the full Hilbert norm
of the synthesized mass feature by the `L²` mass of the test amplitude. -/
theorem norm_sq_fourierMassSynthesis_le (hb : Bornology.IsBounded (Ω : Set Point)) (hs : 0 < s)
    (φ : 𝓓(lowFrequencies s, ℂ)) : ‖fourierMassSynthesis hb hs φ‖ ^ 2 ≤ ‖testValueLinear (lowFrequencies s) φ‖ ^ 2 := by
  let u := fourierMassSynthesis hb hs φ
  let a := testAmplitude φ
  have hlim : Tendsto (fun n : ℕ => ∑ r ∈ Finset.range n, ‖u r‖ ^ 2) atTop (𝓝 (‖u‖ ^ 2)) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) u).tendsto_sum_nat
  have hφ : (∫ η, ‖φ η‖ ^ 2) = ‖testValueLinear (lowFrequencies s) φ‖ ^ 2 := by
    rw [← integral_sq_norm_L2]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (lowFrequencies s : Set Point))
      (f := fun η => ‖φ η‖ ^ 2) (fun η hη => by simp [φ.zero_on_compl hη])]
    apply integral_congr_ae
    have hv : (testValueLinear (lowFrequencies s) φ : Point → ℂ) =ᵐ[volume.restrict (lowFrequencies s : Set Point)]
        (φ : Point → ℂ) := (test_memLp φ).coeFn_toLp
    exact hv.mono fun η hη => congrArg (fun z : ℂ => ‖z‖ ^ 2) hη.symm
  rw [← hφ]
  apply le_of_tendsto' hlim
  intro n
  let f (r : ℕ) (η : Point) := s⁻¹ ^ (r + 1) * frequencyEnergy η ^ r * ‖a η‖ ^ 2
  have hI (r : ℕ) : Integrable (f r) := by
    have hsa := hasCompactSupport_norm_sq (hasCompactSupport_testAmplitude φ)
    exact ((continuous_const.mul (continuous_frequencyEnergy.pow r)).mul
      ((continuous_testAmplitude φ).norm.pow 2)).integrable_of_hasCompactSupport hsa.mul_left
  have hI' : Integrable (fun η => ‖φ η‖ ^ 2) :=
    (φ.continuous.norm.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_norm_sq φ.hasCompactSupport)
  refine (Finset.sum_le_sum (fun r _ => norm_sq_fourierMassDegreeSynthesis_le hb hs φ r)).trans ?_
  change (∑ r ∈ Finset.range n, ∫ η, f r η) ≤ _
  rw [← integral_finsetSum _ (fun r _ => hI r)]
  apply integral_mono_ae (integrable_finsetSum _ (fun r _ => hI r)) hI'
  filter_upwards with η
  have he : ‖a η‖ ^ 2 = frequencyWeight s η ^ 2 * ‖φ η‖ ^ 2 := by
    simp [a, testAmplitude, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [f, ← Finset.sum_mul, ← geometricPartial_eq_sum, he, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (geometricPartial_weight_sq_le hs η n) (sq_nonneg _)).trans_eq (one_mul _)

end PlanarEigenvalueComparison
