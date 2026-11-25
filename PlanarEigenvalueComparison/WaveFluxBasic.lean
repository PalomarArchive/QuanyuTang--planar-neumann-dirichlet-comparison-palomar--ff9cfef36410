module

public import PlanarEigenvalueComparison.PlaneWaveMultiplier
public import PlanarEigenvalueComparison.ComponentCutoffs
public import PlanarEigenvalueComparison.BoundaryPairing
public import PlanarEigenvalueComparison.PoleRemoval
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Component fluxes of modulated Helmholtz fields -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace Topology

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

theorem seedFrequency_apply_zero (κ : ℝ) : seedFrequency κ 0 = κ := by simp [seedFrequency]
theorem seedFrequency_apply_one (κ : ℝ) : seedFrequency κ 1 = 0 := by simp [seedFrequency]

/-- The square-integrable flux field of a solution, after the inverse wave multiplication. -/
@[expose]
def waveFluxField (κ : ℝ) (u : H1 Ω) : GradientL2 Ω :=
  WithLp.toLp 2 ![mulPlaneWaveL2 Ω (-seedFrequency κ)
      (H1.gradient Ω u 0 + (Complex.I * (κ : ℂ)) • H1.value Ω u),
    mulPlaneWaveL2 Ω (-seedFrequency κ) (H1.gradient Ω u 1)]

theorem waveFluxField_apply_zero (κ : ℝ) (u : H1 Ω) : waveFluxField κ u 0 =
    mulPlaneWaveL2 Ω (-seedFrequency κ) (H1.gradient Ω u 0 + (Complex.I * (κ : ℂ)) • H1.value Ω u) := by
  simp [waveFluxField]

theorem waveFluxField_apply_one (κ : ℝ) (u : H1 Ω) : waveFluxField κ u 1 =
    mulPlaneWaveL2 Ω (-seedFrequency κ) (H1.gradient Ω u 1) := by
  simp [waveFluxField]

/-- The flux field as a bounded linear map at a fixed energy. -/
def waveFluxFieldCLM (Ω : Opens Point) (κ : ℝ) : H1 Ω →L[ℂ] GradientL2 Ω :=
  let M := mulPlaneWaveL2 Ω (-seedFrequency κ)
  let D (i : Fin 2) := (PiLp.proj 2 (fun _ : Fin 2 => L2 Ω) i).comp (H1.gradient Ω)
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => L2 Ω)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![M.comp (D 0 + (Complex.I * (κ : ℂ)) • H1.value Ω), M.comp (D 1)])

theorem waveFluxFieldCLM_apply (κ : ℝ) (u : H1 Ω) : waveFluxFieldCLM Ω κ u = waveFluxField κ u := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

set_option maxHeartbeats 1500000 in
theorem waveFluxField_pairing (hb : Bornology.IsBounded (Ω : Set Point)) (κ : ℝ) (v u : H1 Ω) :
    ⟪H1.gradient Ω v, waveFluxField κ u⟫_ℂ =
      helmholtzForm Ω (κ ^ 2) (mulPlaneWaveH1 hb (seedFrequency κ) v) u +
        (Complex.I * (κ : ℂ)) * boundaryCoordinateForm Ω 0 (mulPlaneWaveH1 hb (seedFrequency κ) v) u := by
  let K := seedFrequency κ
  let e := mulPlaneWaveH1 hb K v
  let c := Complex.I * (κ : ℂ)
  have h₀ : H1.gradient Ω e 0 = mulPlaneWaveL2 Ω K (H1.gradient Ω v 0) + c • H1.value Ω e := by
    simpa only [e, K, c, seedFrequency_apply_zero] using gradient_mulPlaneWaveH1 hb K v 0
  have h₁ : H1.gradient Ω e 1 = mulPlaneWaveL2 Ω K (H1.gradient Ω v 1) := by
    simpa only [e, K, seedFrequency_apply_one, Complex.ofReal_zero, mul_zero, zero_smul, add_zero] using
      gradient_mulPlaneWaveH1 hb K v 1
  change _ = (energy Ω e u - ((κ ^ 2 : ℝ) : ℂ) * mass Ω e u) + c * boundaryCoordinateForm Ω 0 e u
  simp only [PiLp.inner_apply, Fin.sum_univ_two, waveFluxField_apply_zero, waveFluxField_apply_one,
    energy_apply, mass_apply, boundaryCoordinateForm_apply, h₀, h₁, ← inner_mulPlaneWaveL2_left,
    inner_add_left, inner_smul_left, inner_add_right, inner_smul_right, Complex.ofReal_pow]
  have hc : (starRingEnd ℂ) c = -c := by simp [c, neg_mul]
  rw [hc]
  linear_combination ((κ : ℂ) ^ 2 * ⟪H1.value Ω e, H1.value Ω u⟫_ℂ) * Complex.I_mul_I

theorem waveFluxField_hasZeroDivergence (hb : Bornology.IsBounded (Ω : Set Point)) {κ : ℝ} {u : H1 Ω}
    (hu : u ∈ helmholtzSolutions Ω (κ ^ 2)) : HasZeroDivergence (waveFluxField κ u) := by
  intro v hv
  have hV := mulPlaneWaveH1_mem_H10 hb (seedFrequency κ) hv
  rw [waveFluxField_pairing hb, hu _ hV, boundaryCoordinateForm_of_left_mem_H10 _ hV, mul_zero, add_zero]

/-- The period measured by the component cutoff. -/
@[expose]
def wavePeriod (χ : ComponentCutoffs (Ω : Set Point)) (κ : ℝ) (C : exteriorComponents (Ω : Set Point))
    (u : H1 Ω) : ℂ := componentFlux χ C (waveFluxField κ u)

def wavePeriodCLM (χ : ComponentCutoffs (Ω : Set Point)) (κ : ℝ) (C : exteriorComponents (Ω : Set Point)) :
    H1 Ω →L[ℂ] ℂ := (innerSL ℂ (H1.gradient Ω (χ.sobolev Ω C))).comp (waveFluxFieldCLM Ω κ)

theorem wavePeriodCLM_apply (χ : ComponentCutoffs (Ω : Set Point)) (κ : ℝ)
    (C : exteriorComponents (Ω : Set Point)) (u : H1 Ω) : wavePeriodCLM χ κ C u = wavePeriod χ κ C u := by
  change ⟪H1.gradient Ω (χ.sobolev Ω C), waveFluxFieldCLM Ω κ u⟫_ℂ =
    ⟪H1.gradient Ω (χ.sobolev Ω C), waveFluxField κ u⟫_ℂ
  rw [waveFluxFieldCLM_apply]

theorem wavePeriod_eq_helmholtzForm (hb : Bornology.IsBounded (Ω : Set Point))
    (χ : ComponentCutoffs (Ω : Set Point)) (κ : ℝ) (C : exteriorComponents (Ω : Set Point)) (u : H1 Ω) :
    wavePeriod χ κ C u = helmholtzForm Ω (κ ^ 2) (mulPlaneWaveH1 hb (seedFrequency κ) (χ.sobolev Ω C)) u +
      (Complex.I * (κ : ℂ)) *
        boundaryCoordinateForm Ω 0 (mulPlaneWaveH1 hb (seedFrequency κ) (χ.sobolev Ω C)) u :=
  waveFluxField_pairing hb κ _ u

set_option maxHeartbeats 2100000 in
theorem sum_componentFlux_eq_zero (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point))
    [Fintype (exteriorComponents (Ω : Set Point))] {W : GradientL2 Ω} (hW : HasZeroDivergence W) :
    ∑ C, componentFlux χ C W = 0 := by
  classical
  let hb := hΩ.2.2.1
  let f (x : Point) := (∑ C, (χ.cutoff C x : ℂ)) - 1
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := (ContDiff.sum fun C _ =>
    Complex.ofRealCLM.contDiff.comp (χ.smooth C)).sub contDiff_const
  have hz (p : Point) (hp : p ∈ frontier (Ω : Set Point)) : f =ᶠ[𝓝 p] 0 := by
    obtain ⟨E, hE, hpE⟩ := exists_exteriorComponent_of_mem_frontier hΩ hp
    let E' : exteriorComponents (Ω : Set Point) := ⟨E, hE⟩
    have hh : ∀ C : exteriorComponents (Ω : Set Point), χ.cutoff C =ᶠ[𝓝 p] fun _ => if C = E' then 1 else 0 := by
      intro C
      by_cases hc : C = E'
      · subst C
        exact (χ.near_frontier E' p hpE).mono fun _ h => by
          rw [if_pos rfl]
          simpa only [Pi.one_apply] using h
      · have hh : p ∉ tsupport (χ.cutoff C) := fun h =>
          Set.disjoint_left.mp (χ.disjoint_support C E' (Ne.symm hc)) h (frontier_subset_closure hpE)
        exact (notMem_tsupport_iff_eventuallyEq.mp hh).mono fun _ h => by
          rw [if_neg hc]
          simpa only [Pi.zero_apply] using h
    have hall : ∀ᶠ x in 𝓝 p, ∀ C : exteriorComponents (Ω : Set Point), χ.cutoff C x = if C = E' then 1 else 0 := by
      exact (Filter.eventually_all_finset Finset.univ).mpr (fun C _ => hh C) |>.mono fun _ hx C => hx C (Finset.mem_univ _)
    filter_upwards [hall] with x hx
    simp only [f, hx, apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, sub_self, Pi.zero_apply]
  let φ := testOfVanishingNearBoundary hb hf hz
  let e := planeWaveH1 hb (0 : Point)
  have he : H1.gradient Ω e = 0 := by
    apply PiLp.ext
    intro i
    simpa [e] using gradient_planeWaveH1 hb (0 : Point) i
  have hφ : (∑ C, χ.sobolev Ω C) - e = H1.ofTest φ := by
    apply H1.value_injective Ω
    rw [map_sub, map_sum, H1.value_ofTest]
    apply Lp.ext
    have hs : ∀ᵐ x ∂volume.restrict (Ω : Set Point), ∀ C : exteriorComponents (Ω : Set Point),
        H1.value Ω (χ.sobolev Ω C) x = (χ.cutoff C x : ℂ) :=
      (Filter.eventually_all_finset Finset.univ).mpr (fun C _ => χ.value_sobolev_ae Ω C) |>.mono
        fun _ hx C => hx C (Finset.mem_univ _)
    filter_upwards [hs, Lp.coeFn_finsetSum (μ := volume.restrict (Ω : Set Point))
      (s := Finset.univ) (fun C : exteriorComponents (Ω : Set Point) => H1.value Ω (χ.sobolev Ω C)),
      value_planeWaveH1_ae hb (0 : Point), Lp.coeFn_sub (∑ C, H1.value Ω (χ.sobolev Ω C)) (H1.value Ω e),
      (test_memLp φ).coeFn_toLp, ae_restrict_mem Ω.isOpen.measurableSet] with x ha hb' hc hd htest hx
    rw [hd, Pi.sub_apply, show H1.value Ω e x = _ from hc, htest, testOfVanishingNearBoundary_apply _ _ _ hx]
    simpa [f, ha, planeWave] using congrArg (fun z : ℂ => z - 1) hb'
  have h := hW (H1.ofTest φ) (H1.ofTest_mem_H10 _)
  rw [← hφ, map_sub, he, sub_zero, map_sum, sum_inner] at h
  simpa only [componentFlux] using h

theorem wavePeriod_outer_eq_zero (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point))
    [Fintype (exteriorComponents (Ω : Set Point))] (outer : exteriorComponents (Ω : Set Point))
    {κ : ℝ} {u : H1 Ω} (hu : u ∈ helmholtzSolutions Ω (κ ^ 2))
    (h : ∀ C, C ≠ outer → wavePeriod χ κ C u = 0) : wavePeriod χ κ outer u = 0 := by
  classical
  have he := sum_componentFlux_eq_zero hΩ χ (waveFluxField_hasZeroDivergence hΩ.2.2.1 hu)
  change ∑ C, wavePeriod χ κ C u = 0 at he
  rwa [Finset.sum_eq_single outer (fun C _ hC => h C hC) (by simp)] at he

end PlanarEigenvalueComparison
