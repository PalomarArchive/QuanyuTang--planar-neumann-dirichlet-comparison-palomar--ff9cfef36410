module

public import PlanarEigenvalueComparison.WaveFluxBasic
public import PlanarEigenvalueComparison.StreamFunction
public import PlanarEigenvalueComparison.FirstOrderSystem

/-! # Recovering the twisted conjugate from the stream function -/

public noncomputable section

set_option maxSynthPendingDepth 6

open TopologicalSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

set_option maxHeartbeats 1650000 in
theorem firstOrderPair_of_stream (hb : Bornology.IsBounded (Ω : Set Point)) {κ : ℝ} {u ψ : H1 Ω}
    (hψ : rotatedGradient Ω ψ = waveFluxField κ u) :
    FirstOrderPair κ u ((-Complex.I) • mulPlaneWaveH1 hb (seedFrequency κ) ψ) := by
  let K := seedFrequency κ
  let e := mulPlaneWaveH1 hb K ψ
  let c := Complex.I * (κ : ℂ)
  have h₀ : H1.gradient Ω ψ 0 = -mulPlaneWaveL2 Ω (-K) (H1.gradient Ω u 1) := by
    have h := congrArg (fun a : GradientL2 Ω => a 1) hψ
    change rotateField Ω (H1.gradient Ω ψ) 1 = waveFluxField κ u 1 at h
    rw [rotateField_apply_one, waveFluxField_apply_one] at h
    simpa only [neg_neg] using congrArg (fun v : L2 Ω => -v) h
  have h₁ : H1.gradient Ω ψ 1 = mulPlaneWaveL2 Ω (-K)
      (H1.gradient Ω u 0 + (Complex.I * (κ : ℂ)) • H1.value Ω u) := by
    have h := congrArg (fun a : GradientL2 Ω => a 0) hψ
    change rotateField Ω (H1.gradient Ω ψ) 0 = waveFluxField κ u 0 at h
    rw [rotateField_apply_zero, waveFluxField_apply_zero] at h
    exact h
  have he₀ : H1.gradient Ω e 0 = -H1.gradient Ω u 1 + c • H1.value Ω e := by
    change H1.gradient Ω (mulPlaneWaveH1 hb K ψ) 0 = _
    rw [gradient_mulPlaneWaveH1 hb K ψ 0, h₀, map_neg, mulPlaneWaveL2_cancel,
      show K 0 = κ from seedFrequency_apply_zero κ]
  have he₁ : H1.gradient Ω e 1 = H1.gradient Ω u 0 + c • H1.value Ω u := by
    change H1.gradient Ω (mulPlaneWaveH1 hb K ψ) 1 = _
    rw [gradient_mulPlaneWaveH1 hb K ψ 1, h₁, mulPlaneWaveL2_cancel,
      show K 1 = 0 from seedFrequency_apply_one κ, Complex.ofReal_zero, mul_zero, zero_smul, add_zero]
  have hneg : (-Complex.I) • (-H1.gradient Ω u 1) = Complex.I • H1.gradient Ω u 1 := by
    rw [smul_neg, neg_smul, neg_neg]
  have hc : (-Complex.I) * c = (κ : ℂ) := by
    dsimp only [c]
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  constructor
  · change H1.gradient Ω ((-Complex.I) • e) 0 = c • H1.value Ω ((-Complex.I) • e) + Complex.I • H1.gradient Ω u 1
    rw [map_smul, PiLp.smul_apply, he₀, smul_add, hneg, map_smul, smul_comm (-Complex.I) c]
    exact add_comm _ _
  · change H1.gradient Ω ((-Complex.I) • e) 1 = _
    rw [map_smul, PiLp.smul_apply, he₁, smul_add, smul_smul, hc]

end PlanarEigenvalueComparison
