module

public import PlanarEigenvalueComparison.FourierContinuity
public import PlanarEigenvalueComparison.WeightedFourier
public import PlanarEigenvalueComparison.DenseTests
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Plane-wave synthesis and its `L²` contraction bound -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

/-- The Fourier synthesis of a compactly supported amplitude, as an `L²`
function on the domain. -/
def fourierSynthesis (hb : Bornology.IsBounded (Ω : Set Point)) (a : Point → ℂ) : L2 Ω :=
  ∫ η, a η • H1.value Ω (planeWaveH1 hb (angularFrequency η))

private theorem integrable_fourierSynthesis_integrand (hb : Bornology.IsBounded (Ω : Set Point))
    {a : Point → ℂ} (ha : Continuous a) (hacs : HasCompactSupport a) :
    Integrable (fun η => a η • H1.value Ω (planeWaveH1 hb (angularFrequency η))) := by
  have hK : Continuous angularFrequency := by
    have hc : Continuous (fun _ : Point => (2 * Real.pi : ℝ)) := continuous_const
    exact hc.smul continuous_id
  apply (ha.smul ((continuous_value_planeWaveH1 hb).comp hK)).integrable_of_hasCompactSupport
  apply hacs.mono'
  intro η hη
  by_contra hbad
  apply hη
  change a η • H1.value Ω (planeWaveH1 hb (angularFrequency η)) = 0
  rw [image_eq_zero_of_notMem_tsupport hbad, zero_smul]

/-- Pairing the synthesized wave with a domain function pairs the amplitude
with the Fourier transform of the domain function's zero extension. -/
theorem inner_fourierSynthesis (hb : Bornology.IsBounded (Ω : Set Point))
    {a : Point → ℂ} (ha : Continuous a) (hacs : HasCompactSupport a) (v : L2 Ω) :
    ⟪v, fourierSynthesis hb a⟫_ℂ = ∫ η, star (fourierOfDomain v η) * a η := by
  let L := (innerSL ℂ v : L2 Ω →L[ℂ] ℂ)
  change L (∫ η, a η • H1.value Ω (planeWaveH1 hb (angularFrequency η))) = _
  rw [← L.integral_comp_comm (integrable_fourierSynthesis_integrand hb ha hacs)]
  apply integral_congr_ae
  filter_upwards with η
  rw [fourierOfDomain_eq_inner_planeWave hb v η]
  change ⟪v, a η • H1.value Ω (planeWaveH1 hb (angularFrequency η))⟫_ℂ = _
  rw [inner_smul_right, Complex.star_def, inner_conj_symm, mul_comm]
  rfl

set_option maxHeartbeats 1200000 in
theorem norm_fourierSynthesis_le (hb : Bornology.IsBounded (Ω : Set Point))
    {a : Point → ℂ} (ha : Continuous a) (hacs : HasCompactSupport a) :
    ‖fourierSynthesis hb a‖ ^ 2 ≤ ∫ η, ‖a η‖ ^ 2 := by
  let v := fourierSynthesis hb a
  have hF := fourierOfDomain_memLp hb v
  have hA := ha.memLp_of_hasCompactSupport hacs (p := 2) (μ := (volume : Measure Point))
  let f := hF.toLp (fourierOfDomain v)
  let z := hA.toLp a
  have he : ⟪v, v⟫_ℂ = ⟪f, z⟫_ℂ := by
    rw [show ⟪v, v⟫_ℂ = ∫ η, star (fourierOfDomain v η) * a η from inner_fourierSynthesis hb ha hacs v,
      MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp, hA.coeFn_toLp] with η hη hx
    change star (fourierOfDomain v η) * a η = ⟪f η, z η⟫_ℂ
    rw [show f η = fourierOfDomain v η from hη, show z η = a η from hx]
    simp [RCLike.inner_apply, mul_comm]
  have hnormSq (h : Point → ℂ) (hm : MemLp h 2 (volume : Measure Point)) :
      ‖hm.toLp h‖ ^ 2 = ∫ η, ‖h η‖ ^ 2 := by
    rw [← integral_sq_norm_L2]
    exact integral_congr_ae (hm.coeFn_toLp.mono fun _ hx => congrArg (fun y : ℂ => ‖y‖ ^ 2) hx)
  have hnorm : ‖f‖ = ‖v‖ := by
    have h := (hnormSq (fourierOfDomain v) hF).trans (integral_sq_norm_fourierOfDomain hb v)
    have hsqrt := congrArg Real.sqrt h
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hbound : ‖v‖ ^ 2 ≤ ‖v‖ * ‖z‖ := by
    calc
      _ = ‖⟪v, v⟫_ℂ‖ := by simp [inner_self_eq_norm_sq_to_K, norm_pow]
      _ ≤ _ := by rw [he, ← hnorm]; exact norm_inner_le_norm f z
  have hnormvz : ‖v‖ ≤ ‖z‖ := by
    by_cases h : ‖v‖ = 0
    · rw [h]; exact norm_nonneg _
    · have hp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (fun he => h he.symm)
      rw [pow_two] at hbound
      exact le_of_mul_le_mul_left hbound hp
  exact (pow_le_pow_left₀ (norm_nonneg _) hnormvz 2).trans_eq (hnormSq a hA)

set_option maxHeartbeats 1700000 in
theorem weightedFourierRestriction_adjoint_test (hb : Bornology.IsBounded (Ω : Set Point)) (s : ℝ)
    (φ : 𝓓(lowFrequencies s, ℂ)) :
    (weightedFourierRestriction hb s).adjoint (testValueLinear (lowFrequencies s) φ) =
      fourierSynthesis hb (fun η => (frequencyWeight s η : ℂ) * φ η) := by
  let a (η : Point) := (frequencyWeight s η : ℂ) * φ η
  have ha : Continuous a := (Complex.continuous_ofReal.comp (continuous_frequencyWeight s)).mul φ.continuous
  have hcs : HasCompactSupport a := φ.hasCompactSupport.mul_left
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, inner_fourierSynthesis hb ha hcs, MeasureTheory.L2.inner_def]
  have hφ : (testValueLinear (lowFrequencies s) φ : Point → ℂ) =ᵐ[volume.restrict (lowFrequencies s : Set Point)]
      (φ : Point → ℂ) := by
    change (H1.value (lowFrequencies s) (H1.ofTest φ) : Point → ℂ) =ᵐ[_] _
    rw [H1.value_ofTest]
    exact (test_memLp φ).coeFn_toLp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (lowFrequencies s : Set Point))
    (μ := volume) (f := fun η => star (fourierOfDomain v η) * a η)
    (fun η hη => by simp [a, φ.zero_on_compl hη])]
  apply integral_congr_ae
  filter_upwards [weightedFourierRestriction_ae hb s v, hφ] with η hV hφ'
  rw [hV, hφ']
  simp only [RCLike.inner_apply, Complex.star_def, map_mul, Complex.conj_ofReal, a]
  ring

end PlanarEigenvalueComparison
