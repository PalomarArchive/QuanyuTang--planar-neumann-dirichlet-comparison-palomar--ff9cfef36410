module

public import PlanarEigenvalueComparison.FourierEnergy
import PlanarEigenvalueComparison.WeakTests
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Recovering a global weak gradient from Fourier multipliers -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped Distributions FourierTransform InnerProductSpace SchwartzMap

namespace PlanarEigenvalueComparison

/-- Complex `L²` of the entire plane with Lebesgue measure. -/
abbrev PlaneL2 := Lp ℂ 2 (volume : Measure Point)

private theorem fourier_schwartz_partial (φ : 𝓢(Point, ℂ)) (i : Fin 2) (η : Point) :
    (𝓕 (∂_{EuclideanSpace.single i (1 : ℝ)} φ) : 𝓢(Point, ℂ)) η =
      (Complex.I * (angularFrequency η i : ℂ)) * (𝓕 φ) η := by
  let e := EuclideanSpace.single i (1 : ℝ)
  have hg : (fun x : Point => ⟪x, e⟫_ℝ).HasTemperateGrowth := ((innerSL ℝ).flip e).hasTemperateGrowth
  change (𝓕 (∂_{e} φ) : 𝓢(Point, ℂ)) η = _
  rw [SchwartzMap.fourier_lineDerivOp_eq φ e, SchwartzMap.smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg]
  have he : ⟪η, e⟫_ℝ = η i := by simp [e, EuclideanSpace.inner_single_right]
  simp only [he, Complex.real_smul, smul_eq_mul, angularFrequency, PiLp.smul_apply]
  push_cast
  ring

private theorem fourierLp_ae_eq_schwartz (φ : 𝓢(Point, ℂ)) :
    (𝓕 (φ.toLp 2) : PlaneL2) =ᵐ[volume] (𝓕 φ : 𝓢(Point, ℂ)) := by
  have he := φ.coeFn_toLp 2 volume
  have hi : Integrable (φ.toLp 2 : Point → ℂ) := φ.integrable.congr he.symm
  refine (fourierLp_ae_eq_fourier_integral _ hi).trans (Eventually.of_forall fun η => ?_)
  rw [SchwartzMap.fourier_coe]
  exact Real.fourier_congr_ae he η

set_option maxHeartbeats 3600000 in
private theorem inner_partial_eq_neg_of_fourier (u g : PlaneL2) (φ : 𝓢(Point, ℂ)) (i : Fin 2)
    (h : (𝓕 g : PlaneL2) =ᵐ[volume] fun η =>
      (Complex.I * (angularFrequency η i : ℂ)) * (𝓕 u : PlaneL2) η) :
    ⟪(∂_{EuclideanSpace.single i (1 : ℝ)} φ : 𝓢(Point, ℂ)).toLp 2, u⟫_ℂ =
      -⟪φ.toLp 2, g⟫_ℂ := by
  let ψ := (∂_{EuclideanSpace.single i (1 : ℝ)} φ : 𝓢(Point, ℂ))
  change ⟪ψ.toLp 2, u⟫_ℂ = -⟪φ.toLp 2, g⟫_ℂ
  have hleft : ⟪(𝓕 (ψ.toLp 2) : PlaneL2), (𝓕 u : PlaneL2)⟫_ℂ = ⟪ψ.toLp 2, u⟫_ℂ :=
    Lp.inner_fourier_eq (ψ.toLp 2) u
  have hright : ⟪(𝓕 (φ.toLp 2) : PlaneL2), (𝓕 g : PlaneL2)⟫_ℂ = ⟪φ.toLp 2, g⟫_ℂ :=
    Lp.inner_fourier_eq (φ.toLp 2) g
  suffices ht : ⟪(𝓕 (ψ.toLp 2) : PlaneL2), (𝓕 u : PlaneL2)⟫_ℂ =
      -⟪(𝓕 (φ.toLp 2) : PlaneL2), (𝓕 g : PlaneL2)⟫_ℂ by
    rw [hleft, hright] at ht
    exact ht
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [fourierLp_ae_eq_schwartz ψ, fourierLp_ae_eq_schwartz φ, h] with η hψ hφ hη
  let c := Complex.I * (angularFrequency η i : ℂ)
  have hΨ : (𝓕 ψ : 𝓢(Point, ℂ)) η = c * (𝓕 φ : 𝓢(Point, ℂ)) η := fourier_schwartz_partial φ i η
  have hG : (𝓕 g : PlaneL2) η = c * (𝓕 u : PlaneL2) η := hη
  rw [hψ, hφ, hG, hΨ]
  have hc : (starRingEnd ℂ) c = -c := by dsimp [c]; rw [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  change ⟪c • (𝓕 φ : 𝓢(Point, ℂ)) η, (𝓕 u : PlaneL2) η⟫_ℂ =
    -⟪(𝓕 φ : 𝓢(Point, ℂ)) η, c • (𝓕 u : PlaneL2) η⟫_ℂ
  rw [inner_smul_left, inner_smul_right, hc, neg_mul]

private def asWholePlaneValue (u : PlaneL2) : L2 (⊤ : Opens Point) :=
  ((Lp.memLp u).restrict _).toLp (u : Point → ℂ)

private theorem asWholePlaneValue_ae (u : PlaneL2) :
    asWholePlaneValue u =ᵐ[volume.restrict ((⊤ : Opens Point) : Set Point)] (u : Point → ℂ) :=
  ((Lp.memLp u).restrict _).coeFn_toLp

set_option maxHeartbeats 2300000 in
/-- An `L²` function on the plane has the given weak partial derivatives
when the Fourier transforms satisfy the derivative multipliers. -/
theorem exists_H1_of_fourierGradient (u : PlaneL2) (g : Fin 2 → PlaneL2) (h : ∀ i,
    (𝓕 (g i) : PlaneL2) =ᵐ[volume] fun η => (Complex.I * (angularFrequency η i : ℂ)) * (𝓕 u : PlaneL2) η) :
    ∃ v : H1 (⊤ : Opens Point),
      H1.value ⊤ v =ᵐ[volume.restrict ((⊤ : Opens Point) : Set Point)] (u : Point → ℂ) ∧
      ∀ i, H1.gradient ⊤ v i =ᵐ[volume.restrict ((⊤ : Opens Point) : Set Point)] (g i : Point → ℂ) := by
  let U := (⊤ : Opens Point)
  let vv := asWholePlaneValue u
  let gg : GradientL2 U := WithLp.toLp 2 fun i => asWholePlaneValue (g i)
  have hw : IsWeakGradient vv gg := by
    intro i φ
    let m := EuclideanSpace.single i (1 : ℝ)
    let φc := complexTest φ
    let Φ : 𝓢(Point, ℂ) := φc.hasCompactSupport.toSchwartzMap φc.contDiff
    have hΦ (x : Point) : Φ x = (φ x : ℂ) := by
      change φc x = _
      simp [φc, complexTest, TestFunction.postcompCLM_apply]
    let Ψ := (∂_{m} Φ : 𝓢(Point, ℂ))
    have hΨ (x : Point) : Ψ x = (testPartial i φ x : ℂ) := by
      rw [show Ψ x = fderiv ℝ Φ x m from SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _]
      have hF : (Φ : Point → ℂ) = φc := rfl
      rw [hF, ← testPartial_apply, testPartial_complexTest]
    have hpair (a : 𝓢(Point, ℂ)) (b : 𝓓(U, ℝ)) (ha : ∀ x, a x = (b x : ℂ)) (f : PlaneL2) :
        ⟪realTestValue b, asWholePlaneValue f⟫_ℂ = ⟪a.toLp 2, f⟫_ℂ := by
      let F (x : Point) := ⟪(realTestValue b : Point → ℂ) x, (asWholePlaneValue f : Point → ℂ) x⟫_ℂ
      have hμ : volume.restrict (U : Set Point) = (volume : Measure Point) := by simp [U]
      have hAe : ae (volume : Measure Point) ≤ ae (volume.restrict (U : Set Point)) := by rw [hμ]
      have h₁ : (realTestValue b : Point → ℂ) =ᵐ[volume] fun x => (b x : ℂ) := by
        exact ((realTest_memLp b).coeFn_toLp).filter_mono hAe
      have h₂ : (asWholePlaneValue f : Point → ℂ) =ᵐ[volume] f := (asWholePlaneValue_ae f).filter_mono hAe
      refine (show ⟪realTestValue b, asWholePlaneValue f⟫_ℂ = ∫ x, F x ∂volume.restrict (U : Set Point) from rfl).trans ?_
      refine (congrArg (fun μ : Measure Point => ∫ x, F x ∂μ) hμ).trans ?_
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [h₁, h₂, a.coeFn_toLp 2 volume] with x hx hy hz
      change ⟪realTestValue b x, asWholePlaneValue f x⟫_ℂ = _
      rw [hx, hy, hz, ha]
    change ⟪realTestValue (testPartial i φ), vv⟫_ℂ = -⟪realTestValue φ, asWholePlaneValue (g i)⟫_ℂ
    rw [hpair Ψ _ hΨ u, hpair Φ _ hΦ (g i)]
    exact inner_partial_eq_neg_of_fourier u (g i) Φ i (h i)
  let v : H1 U := ⟨WithLp.toLp 2 (vv, gg), hw⟩
  exact ⟨v, asWholePlaneValue_ae u, fun i => asWholePlaneValue_ae (g i)⟩

end PlanarEigenvalueComparison
