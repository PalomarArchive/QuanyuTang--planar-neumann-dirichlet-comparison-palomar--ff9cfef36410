module

public import PlanarEigenvalueComparison.GlobalTranslations
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.Algebra.Support

/-! # Smooth convolution and the weak derivative of a global Sobolev function -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Set TopologicalSpace
open scoped Convolution Distributions Pointwise

namespace PlanarEigenvalueComparison

/-- Convolve a global `L²` function with a real smooth kernel. -/
def smoothConvolution (ρ : Point → ℝ) (u : L2 WholePlane) (x : Point) : ℂ := ∫ y, ρ (x - y) • u y

private def convolutionScalar : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul (E := ℂ) ℝ ℝ).flip

private theorem smoothConvolution_eq_convolution (ρ : Point → ℝ) (u : L2 WholePlane) :
    smoothConvolution ρ u = (u : Point → ℂ) ⋆[convolutionScalar, volume] ρ := by
  funext x
  rw [convolution_def, smoothConvolution]
  rfl

theorem contDiff_smoothConvolution {ρ : Point → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) (u : L2 WholePlane) : ContDiff ℝ (⊤ : ℕ∞) (smoothConvolution ρ u) := by
  rw [smoothConvolution_eq_convolution]
  exact hc.contDiff_convolution_right convolutionScalar (locallyIntegrable_globalL2 u) hρ

private theorem smoothConvolution_deriv_integral {ρ : Point → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) (u : L2 WholePlane) (x v : Point) :
    fderiv ℝ (smoothConvolution ρ u) x v = ∫ y, (fderiv ℝ ρ (x - y) v) • u y := by
  have hu := locallyIntegrable_globalL2 u
  rw [smoothConvolution_eq_convolution, (hc.hasFDerivAt_convolution_right convolutionScalar hu
    (hρ.of_le (by simp)) x).fderiv]
  rw [convolution_precompR_apply convolutionScalar hu (hc.fderiv ℝ) (hρ.continuous_fderiv (by simp))]
  rw [convolution_def]
  rfl

set_option maxHeartbeats 1150000 in
/-- Derivatives of the convolution are the convolutions of the original weak derivatives. -/
theorem fderiv_smoothConvolution_weakGradient {ρ : Point → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) (u : H1 WholePlane) (x : Point) (i : Fin 2) :
    fderiv ℝ (smoothConvolution ρ (H1.value WholePlane u)) x (EuclideanSpace.single i 1) =
      smoothConvolution ρ (H1.gradient WholePlane u i) x := by
  let f (y : Point) := ρ (x - y)
  let e := (Homeomorph.neg Point).trans (Homeomorph.addRight x)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := hρ.comp (contDiff_const.sub contDiff_id)
  have hfc : HasCompactSupport f := by
    have hfe : f = ρ ∘ e := funext fun y => by simp [f, e, sub_eq_add_neg, add_comm]
    rw [hfe]
    exact hc.comp_homeomorph e
  let φ : 𝓓(WholePlane, ℝ) := ⟨f, hf, hfc, subset_univ _⟩
  let v := EuclideanSpace.single i (1 : ℝ)
  have hD (y : Point) : fderiv ℝ (φ : Point → ℝ) y v = -(fderiv ℝ ρ (x - y) v) := by
    have hh := ((hρ.differentiable (by simp)) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    change HasFDerivAt (fun y => ρ (x - y)) _ y at hh
    change fderiv ℝ (fun y => ρ (x - y)) y v = _
    rw [hh.fderiv]
    simp [v]
  have he := (isWeakGradient_iff_integral.mp u.property) i φ
  change (∫ y, fderiv ℝ (φ : Point → ℝ) y v • H1.value WholePlane u y ∂wholePlaneMeasure) =
    -(∫ y, φ y • H1.gradient WholePlane u i y ∂wholePlaneMeasure) at he
  simp_rw [integral_wholePlane, hD, neg_smul, integral_neg] at he
  rw [smoothConvolution_deriv_integral hρ hc, smoothConvolution]
  exact neg_injective he

set_option maxHeartbeats 900000 in
theorem tsupport_smoothConvolution_subset {ρ : Point → ℝ} (hρ : HasCompactSupport ρ)
    {K : Set Point} (hK : IsCompact K) {u : L2 WholePlane}
    (hu : ∀ᵐ y ∂volume, y ∉ K → u y = 0) : tsupport (smoothConvolution ρ u) ⊆ K + tsupport ρ := by
  apply closure_minimal _ (hK.add hρ).isClosed
  intro x hx
  by_contra hbad
  apply hx
  have hzero : (fun y => ρ (x - y) • u y) =ᵐ[volume] (0 : Point → ℂ) := by
    filter_upwards [hu] with y hy
    by_cases hyK : y ∈ K
    · have hz : x - y ∉ tsupport ρ := fun h => hbad ⟨y, hyK, x - y, h, by abel⟩
      simp [image_eq_zero_of_notMem_tsupport hz]
    · simp [hy hyK]
  rw [smoothConvolution, integral_congr_ae hzero]
  simp

end PlanarEigenvalueComparison
