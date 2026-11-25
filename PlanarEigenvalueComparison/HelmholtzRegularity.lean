module

public import PlanarEigenvalueComparison.Fourier
public import PlanarEigenvalueComparison.Regularity.Interior
import PlanarEigenvalueComparison.WeakTests

/-! # Interior analyticity and unique continuation for the weak Laplacian -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace Topology

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

private theorem integrable_realTest_smul (φ : 𝓓(Ω, ℝ)) (u : L2 Ω) :
    Integrable (fun x => φ x • u x) (volume.restrict (Ω : Set Point)) := by
  apply (MeasureTheory.L2.integrable_inner (realTestValue φ) u).congr
  filter_upwards [(realTest_memLp φ).coeFn_toLp] with x hx
  change ⟪(realTest_memLp φ).toLp _ x, u x⟫_ℂ = φ x • u x
  rw [hx]
  simp [RCLike.inner_apply, Complex.real_smul, mul_comm]

set_option maxHeartbeats 1200000 in
theorem integral_test_laplacian_eq_neg_energy (u : H1 Ω) (φ : 𝓓(Ω, ℝ)) :
    (∫ x in (Ω : Set Point), Laplacian.laplacian (φ : Point → ℝ) x • H1.value Ω u x) =
      -energy Ω (H1.ofTest (complexTest φ)) u := by
  let ψ (i : Fin 2) := testPartial i (testPartial i φ)
  have hψ (x : Point) : Laplacian.laplacian (φ : Point → ℝ) x = ∑ i, ψ i x := by
    have h := FourthRatio.laplacian_eq_sum φ.contDiff x
    simp_rw [EuclideanSpace.basisFun_apply] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    rw [show ψ i = testPartial i (testPartial i φ) from rfl, testPartial_apply]
    congr 1
  simp_rw [hψ, Finset.sum_smul]
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_realTest_smul (ψ i) (H1.value Ω u)),
    energy_apply, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← inner_realTestValue, gradient_of_complexTest]
  exact u.property i (testPartial i φ)

theorem weak_helmholtz_test {u : H1 Ω} {s : ℝ} (hu : u ∈ helmholtzSolutions Ω s)
    (φ : 𝓓(Ω, ℝ)) :
    (∫ x in (Ω : Set Point), Laplacian.laplacian (φ : Point → ℝ) x • H1.value Ω u x) =
      -(s : ℂ) * ∫ x in (Ω : Set Point), φ x • H1.value Ω u x := by
  let v := H1.ofTest (complexTest φ)
  have h : helmholtzForm Ω s v u = 0 := hu v (H1.ofTest_mem_H10 _)
  change energy Ω v u - (s : ℂ) * mass Ω v u = 0 at h
  have hq : energy Ω v u = (s : ℂ) * mass Ω v u := sub_eq_zero.mp h
  rw [integral_test_laplacian_eq_neg_energy, show H1.ofTest (complexTest φ) = v from rfl, hq, mass_apply]
  rw [show H1.value Ω v = realTestValue φ from value_of_complexTest φ, inner_realTestValue, neg_mul]

private theorem integral_realTest_scalarPart (L : ℂ →L[ℝ] ℝ) (u : L2 Ω) (φ : 𝓓(Ω, ℝ)) :
    (∫ x, L ((Ω : Set Point).indicator (u : Point → ℂ) x) * φ x) =
      L (∫ x in (Ω : Set Point), φ x • u x) := by
  have he : (fun x => L ((Ω : Set Point).indicator (u : Point → ℂ) x) * φ x) =
      (Ω : Set Point).indicator (fun x => L (φ x • u x)) := by
    funext x
    by_cases hx : x ∈ (Ω : Set Point)
    · rw [indicator_of_mem hx, indicator_of_mem hx, map_smul, smul_eq_mul, mul_comm]
    · simp [hx]
  rw [he, integral_indicator Ω.isOpen.measurableSet]
  exact L.integral_comp_comm (integrable_realTest_smul φ u)

set_option maxHeartbeats 1900000 in
private theorem exists_analytic_scalarPart (hb : Bornology.IsBounded (Ω : Set Point))
    {u : H1 Ω} {s : ℝ} (hs : 0 ≤ s) (hu : u ∈ helmholtzSolutions Ω s) (L : ℂ →L[ℝ] ℝ) :
    ∃ f : Point → ℝ, AnalyticOnNhd ℝ f (Ω : Set Point) ∧
      (fun x => L (H1.value Ω u x)) =ᵐ[volume.restrict (Ω : Set Point)] f := by
  let v := H1.value Ω u
  let U := fun x => L ((Ω : Set Point).indicator (v : Point → ℂ) x)
  have hU : Integrable U := L.integrable_comp (integrable_domain_indicator hb v)
  have hrep : U =ᵐ[volume.restrict (Ω : Set Point)] (fun x => L (v x)) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact congrArg L (indicator_of_mem hx _)
  have hweak (φ : Point → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
      (hD : tsupport φ ⊆ (Ω : Set Point)) :
      (∫ x, U x * Laplacian.laplacian φ x) = -s * ∫ x, U x * φ x := by
    let ψ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hc, hD⟩
    have hΔsupp : tsupport (Laplacian.laplacian φ) ⊆ tsupport φ :=
      closure_minimal (fun x hx => by
        by_contra hn
        exact hx (FourthRatio.laplacian_eq_zero_of_notMem_tsupport hn)) (isClosed_tsupport _)
    let ψΔ : 𝓓(Ω, ℝ) := ⟨Laplacian.laplacian φ, FourthRatio.contDiff_laplacian hφ,
      FourthRatio.hasCompactSupport_laplacian hc, hΔsupp.trans hD⟩
    change (∫ x, U x * ψΔ x) = -s * ∫ x, U x * ψ x
    rw [show (∫ x, U x * ψΔ x) = L (∫ x in (Ω : Set Point), ψΔ x • v x) from
        integral_realTest_scalarPart L v ψΔ,
      show (∫ x, U x * ψ x) = L (∫ x in (Ω : Set Point), ψ x • v x) from
        integral_realTest_scalarPart L v ψ]
    change L (∫ x in (Ω : Set Point), Laplacian.laplacian (ψ : Point → ℝ) x • H1.value Ω u x) = _
    rw [weak_helmholtz_test hu ψ]
    simp only [← Complex.ofReal_neg, ← Complex.real_smul, map_smul, smul_eq_mul]
    rfl
  obtain ⟨f, hf, hUeq⟩ := FourthRatio.analytic_rep_of_weak_helmholtz Ω.isOpen hU.locallyIntegrable hs hweak
  exact ⟨f, hf, hrep.symm.trans hUeq⟩

/-- Every weak Helmholtz solution at nonnegative energy on a bounded open
set has a real-analytic representative in its interior. -/
theorem exists_analytic_helmholtzRep (hb : Bornology.IsBounded (Ω : Set Point))
    {u : H1 Ω} {s : ℝ} (hs : 0 ≤ s) (hu : u ∈ helmholtzSolutions Ω s) :
    ∃ f : Point → ℂ, AnalyticOnNhd ℝ f (Ω : Set Point) ∧
      (H1.value Ω u : Point → ℂ) =ᵐ[volume.restrict (Ω : Set Point)] f := by
  obtain ⟨a, ha, ha'⟩ := exists_analytic_scalarPart hb hs hu Complex.reCLM
  obtain ⟨b, hb', hb''⟩ := exists_analytic_scalarPart hb hs hu Complex.imCLM
  let f (x : Point) := (a x : ℂ) + (b x : ℂ) * Complex.I
  refine ⟨f, fun x hx => ?_, ?_⟩
  · exact ((Complex.ofRealCLM.analyticAt (a x)).comp (ha x hx)).add
      (((Complex.ofRealCLM.analyticAt (b x)).comp (hb' x hx)).mul analyticAt_const)
  · filter_upwards [ha', hb''] with x hx hy
    change (H1.value Ω u x).re = a x at hx
    change (H1.value Ω u x).im = b x at hy
    simpa only [f, ← hx, ← hy] using (Complex.re_add_im (H1.value Ω u x)).symm

/-- A weak Helmholtz solution that vanishes on a nonempty interior open
patch of a connected domain vanishes throughout the domain. -/
theorem eq_zero_of_helmholtzRep_eq_zero_on_open (hconn : IsConnected (Ω : Set Point))
    (hb : Bornology.IsBounded (Ω : Set Point)) {u : H1 Ω} {s : ℝ}
    (hs : 0 ≤ s) (hu : u ∈ helmholtzSolutions Ω s) {U : Set Point}
    (hU : IsOpen U) (hne : U.Nonempty) (hsub : U ⊆ (Ω : Set Point))
    (hzero : (H1.value Ω u : Point → ℂ) =ᵐ[volume.restrict U] 0) : u = 0 := by
  obtain ⟨f, hf, huf⟩ := exists_analytic_helmholtzRep hb hs hu
  have hrep : (H1.value Ω u : Point → ℂ) =ᵐ[volume.restrict U] f :=
    ae_restrict_of_ae_restrict_of_subset hsub huf
  have hAE : f =ᵐ[volume.restrict U] (0 : Point → ℂ) := hrep.symm.trans hzero
  have he := Measure.eqOn_open_of_ae_eq hAE hU (hf.continuousOn.mono hsub) continuousOn_const
  obtain ⟨x, hx⟩ := hne
  have hlocal : f =ᶠ[𝓝 x] 0 := Filter.mem_of_superset (hU.mem_nhds hx) fun _ hz => he hz
  have hall := hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconn.isPreconnected (hsub hx) hlocal
  apply H1.value_injective Ω
  rw [map_zero]
  apply Lp.ext
  filter_upwards [huf, ae_restrict_mem Ω.isOpen.measurableSet, Lp.coeFn_zero ℂ 2 (volume.restrict (Ω : Set Point))]
    with y hy hyΩ hy₀
  exact hy.trans ((hall hyΩ).trans hy₀.symm)

end PlanarEigenvalueComparison
