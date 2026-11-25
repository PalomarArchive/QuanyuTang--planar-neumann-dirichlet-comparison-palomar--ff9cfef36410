module

public import PlanarEigenvalueComparison.PeriodMatrices
public import PlanarEigenvalueComparison.OuterSeed

/-! # Matching the period coefficients with the component trace classes -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology Classical

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point} [Fintype (exteriorComponents (Ω : Set Point))]
variable (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point)) (outer : exteriorComponents (Ω : Set Point))

/-- Assemble the outer coefficient and the vector of inner coefficients. -/
def allComponentCoefficients (a₀ : ℂ) (a : innerComponents outer → ℂ) : exteriorComponents (Ω : Set Point) → ℂ := by
  classical
  exact fun C => if h : C = outer then a₀ else a ⟨C, h⟩

@[simp] theorem allComponentCoefficients_outer (a₀ : ℂ) (a : innerComponents outer → ℂ) :
    allComponentCoefficients outer a₀ a outer = a₀ := by simp [allComponentCoefficients]

@[simp] theorem allComponentCoefficients_inner (a₀ : ℂ) (a : innerComponents outer → ℂ) (C : innerComponents outer) :
    allComponentCoefficients outer a₀ a C.val = a C := by simp [allComponentCoefficients, C.property]

/-- A linear combination of the elementary boundary lifts. -/
@[expose]
def periodBoundaryLift (K : Point) (a₀ : ℂ) (a : innerComponents outer → ℂ) : H1 Ω :=
  a₀ • componentBasisWave hΩ χ outer K + ∑ C : innerComponents outer, a C • componentBasisWave hΩ χ C.val K

set_option maxHeartbeats 3200000 in
theorem periodBoundaryLift_sub_componentWaveLift_mem_H10 (K : Point) (a₀ : ℂ) (a : innerComponents outer → ℂ) :
    periodBoundaryLift hΩ χ outer K a₀ a - componentWaveLiftH1 χ outer (allComponentCoefficients outer a₀ a) K hΩ.2.2.1 ∈ H10 Ω := by
  classical
  let hb := hΩ.2.2.1
  let F (x : Point) := a₀ * ((χ.cutoff outer x : ℂ) * planeWave K x) +
    ∑ C : innerComponents outer, a C * ((χ.cutoff C.val x : ℂ) * planeWave K x)
  let c := allComponentCoefficients outer a₀ a
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := (contDiff_const.mul
    ((Complex.ofRealCLM.contDiff.comp (χ.smooth outer)).mul (contDiff_planeWave K))).add
    (ContDiff.sum fun C _ => contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.comp (χ.smooth C.val)).mul (contDiff_planeWave K)))
  have hvalue (C : exteriorComponents (Ω : Set Point)) : H1.value Ω (componentBasisWave hΩ χ C K)
      =ᵐ[volume.restrict (Ω : Set Point)] fun x => (χ.cutoff C x : ℂ) * planeWave K x := by
    filter_upwards [value_cutComponent_ae χ C (planeWaveH1 hb K), value_planeWaveH1_ae hb K] with x hx hy
    change H1.value Ω (cutComponent χ C (planeWaveH1 hb K)) x = _
    rw [hx, hy]
  have he : periodBoundaryLift hΩ χ outer K a₀ a = smoothOnBoundedH1 hb hF := by
    apply H1.value_injective Ω
    let B (C : exteriorComponents (Ω : Set Point)) := H1.value Ω (componentBasisWave hΩ χ C K)
    let d (C : innerComponents outer) := a C • B C.val
    have hB : ∀ᵐ x ∂volume.restrict (Ω : Set Point), ∀ C : exteriorComponents (Ω : Set Point),
        B C x = (χ.cutoff C x : ℂ) * planeWave K x := ae_all_iff.mpr hvalue
    have hS : ∀ᵐ x ∂volume.restrict (Ω : Set Point), ∀ C : innerComponents outer,
        d C x = a C * B C.val x := ae_all_iff.mpr fun C => Lp.coeFn_smul (a C) (B C.val)
    simp only [periodBoundaryLift, map_add, map_sum, map_smul]
    change a₀ • B outer + (∑ C, d C) = H1.value Ω (smoothOnBoundedH1 hb hF)
    apply Lp.ext
    filter_upwards [hB, hS, Lp.coeFn_smul a₀ (B outer), Lp.coeFn_finsetSum (s := Finset.univ) d,
      Lp.coeFn_add (a₀ • B outer) (∑ C, d C), value_smoothOnBoundedH1_ae hb hF] with x hx hs hc hd hh hg
    rw [hh, Pi.add_apply, hc, Pi.smul_apply, smul_eq_mul, hd, Finset.sum_apply, hg, hx]
    exact congrArg (fun z : ℂ => a₀ * ((χ.cutoff outer x : ℂ) * planeWave K x) + z)
      (Finset.sum_congr rfl fun C _ => (hs C).trans (congrArg (fun z : ℂ => a C * z) (hx C.val)))
  rw [he, componentWaveLiftH1, sub_smoothOnBoundedH1]
  apply smoothOnBoundedH1_mem_H10_of_vanishing
  intro p hp
  obtain ⟨C, hC, hpC⟩ := exists_exteriorComponent_of_mem_frontier hΩ hp
  let E : exteriorComponents (Ω : Set Point) := ⟨C, hC⟩
  have h₁ : ∀ᶠ x in 𝓝 p, ∀ D : exteriorComponents (Ω : Set Point), χ.cutoff D x = if D = E then 1 else 0 := by
    apply Filter.eventually_all.mpr
    intro D
    by_cases hD : D = E
    · subst D
      exact (χ.near_frontier E p hpC).mono fun _ h => by
        rw [if_pos rfl]
        simpa only [Pi.one_apply] using h
    · have hz := notMem_tsupport_iff_eventuallyEq.mp (show p ∉ tsupport (χ.cutoff D) from fun h =>
        Set.disjoint_left.mp (χ.disjoint_support D E (Ne.symm hD)) h (frontier_subset_closure hpC))
      exact hz.mono fun _ h => by
        rw [if_neg hD]
        simpa only [Pi.zero_apply] using h
  filter_upwards [h₁, componentWaveLift_eventuallyEq_on_frontier χ outer E c K hpC] with x hx hy
  change F x - componentWaveLift χ outer c K x = 0
  rw [hy, sub_eq_zero]
  unfold F
  by_cases hE : E = outer
  · have hout : χ.cutoff outer x = 1 := (hx outer).trans (if_pos hE.symm)
    have hzero (D : innerComponents outer) : χ.cutoff D.val x = 0 :=
      (hx D.val).trans (if_neg (fun h => D.property (h.trans hE)))
    have hc : c E = a₀ := by rw [hE]; exact allComponentCoefficients_outer outer a₀ a
    rw [hout, hc]
    simp [hzero]
  · let j : innerComponents outer := ⟨E, hE⟩
    have hout : χ.cutoff outer x = 0 := (hx outer).trans (if_neg (Ne.symm hE))
    have hj : χ.cutoff j.val x = 1 := (hx E).trans (if_pos rfl)
    have hzero (D : innerComponents outer) (hDj : D ≠ j) : χ.cutoff D.val x = 0 :=
      (hx D.val).trans (if_neg (fun h => hDj (Subtype.ext h)))
    have hc : c E = a j := allComponentCoefficients_inner outer a₀ a j
    rw [hout, hc, Finset.sum_eq_single j]
    · simp [hj]
    · intro D _ hD
      simp [hzero D hD]
    · simp

end PlanarEigenvalueComparison
