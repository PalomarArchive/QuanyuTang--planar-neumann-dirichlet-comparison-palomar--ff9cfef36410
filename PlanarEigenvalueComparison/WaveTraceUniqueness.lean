module

public import PlanarEigenvalueComparison.ComponentWaveLift
public import PlanarEigenvalueComparison.PlaneWaveMultiplier
public import PlanarEigenvalueComparison.Rellich

/-! # Uniqueness of component coefficients in the weak Dirichlet trace -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

set_option maxHeartbeats 3200000 in
/-- If a smooth lift belongs to `H¹₀` and equals a single scaled wave near
an interface point, that scale is zero. -/
theorem coefficient_eq_zero_of_componentTrace {F : Point → ℂ} (hΩ : IsAdmissible Ω)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF₀ : smoothOnBoundedH1 hΩ.2.2.1 hF ∈ H10 Ω)
    (C : exteriorComponents (Ω : Set Point)) {p : Point} (hp : p ∈ frontier (C : Set Point))
    (K : Point) (c : ℂ) (h : F =ᶠ[𝓝 p] fun x => c * planeWave K x) : c = 0 := by
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp h
  let V : Opens Point := ⟨ball p r, isOpen_ball⟩
  let M : Opens Point := ⊤
  let hΩM : Ω ≤ M := le_top
  let hVM : V ≤ M := le_top
  let Z : H10 Ω := ⟨smoothOnBoundedH1 hΩ.2.2.1 hF, hF₀⟩
  let w := restrictH1 hVM (extendH10 hΩM Z : H1 M)
  let hb : Bornology.IsBounded (V : Set Point) := isBounded_ball
  let v := mulPlaneWaveH1 hb (-K) w
  have hCo : IsOpen (C : Set Point) := by
    obtain ⟨x, _, hx⟩ := C.property
    rw [hx]
    exact (isOpen_exterior (Ω : Set Point)).connectedComponentIn
  have hCsub : (C : Set Point) ⊆ exterior (Ω : Set Point) := by
    obtain ⟨x, _, hx⟩ := C.property
    rw [hx]
    exact connectedComponentIn_subset _ _
  have hpV : p ∈ (V : Set Point) := mem_ball_self hr
  have hVCol : ((V : Set Point) ∩ (C : Set Point)).Nonempty := by
    obtain ⟨x, hx, hxc⟩ := _root_.mem_closure_iff.mp (frontier_subset_closure hp) _ V.isOpen hpV
    exact ⟨x, hx, hxc⟩
  have hVΩ : ((V : Set Point) ∩ (Ω : Set Point)).Nonempty := by
    have hpΩ := frontier_exteriorComponent_subset Ω.isOpen C.property hp
    obtain ⟨x, hx, hxΩ⟩ := _root_.mem_closure_iff.mp (frontier_subset_closure hpΩ) _ V.isOpen hpV
    exact ⟨x, hx, hxΩ⟩
  have hsub : (V : Set Point) ∩ (Ω : Set Point) ⊆ (Ω : Set Point) := inter_subset_right
  have hw : (H1.value V w : Point → ℂ) =ᵐ[volume.restrict (V : Set Point)]
      (Ω : Set Point).indicator (fun x => c * planeWave K x) := by
    refine (value_restrict_extendH10_ae hΩM hVM Z).trans ?_
    have hΩV : ∀ᵐ x ∂volume.restrict ((V : Set Point) ∩ (Ω : Set Point)),
        H1.value Ω (Z : H1 Ω) x = c * planeWave K x := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (value_smoothOnBoundedH1_ae hΩ.2.2.1 hF),
        ae_restrict_mem (V.isOpen.inter Ω.isOpen).measurableSet]
        with x hx hxV
      exact hx.trans (hR hxV.1)
    rw [inter_comm, ← Measure.restrict_restrict Ω.isOpen.measurableSet] at hΩV
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp hΩV] with x hx
    by_cases hm : x ∈ (Ω : Set Point)
    · rw [indicator_of_mem hm, indicator_of_mem hm, hx hm]
    · rw [indicator_of_notMem hm, indicator_of_notMem hm]
  have hpart (i : Fin 2) : H1.gradient V w i = (Complex.I * (K i : ℂ)) • H1.value V w := by
    apply Lp.ext
    have hg := gradient_restrict_extendH10_ae hΩM hVM Z i
    have hgrad : ∀ᵐ x ∂volume.restrict ((V : Set Point) ∩ (Ω : Set Point)),
        H1.gradient Ω (Z : H1 Ω) i x = (Complex.I * (K i : ℂ)) * (c * planeWave K x) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (gradient_smoothOnBoundedH1_ae hΩ.2.2.1 hF i),
        ae_restrict_mem (V.isOpen.inter Ω.isOpen).measurableSet]
        with x hx hxV
      have he : F =ᶠ[𝓝 x] fun y => c * planeWave K y :=
        Filter.mem_of_superset (V.isOpen.mem_nhds hxV.1) hR
      have hd : fderiv ℝ (fun y => c * planeWave K y) x = c • fderiv ℝ (planeWave K) x :=
        fderiv_const_smul ((contDiff_planeWave K).differentiable (by simp) x) c
      rw [hx, he.fderiv_eq, hd]
      simp only [smul_apply, smul_eq_mul, fderiv_planeWave_coordinate]
      ring
    rw [inter_comm, ← Measure.restrict_restrict Ω.isOpen.measurableSet] at hgrad
    filter_upwards [hg, hw, Lp.coeFn_smul (Complex.I * (K i : ℂ)) (H1.value V w),
      (ae_restrict_iff' Ω.isOpen.measurableSet).mp hgrad] with x hx hy hs hxV
    rw [hx, hs, Pi.smul_apply, hy]
    by_cases hxΩ : x ∈ (Ω : Set Point)
    · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ]
      exact hxV hxΩ
    · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, smul_zero]
  have hv : H1.gradient V v = 0 := by
    apply PiLp.ext
    intro i
    change H1.gradient V (mulPlaneWaveH1 hb (-K) w) i = 0
    rw [gradient_mulPlaneWaveH1, hpart, map_smul, value_mulPlaneWaveH1, PiLp.neg_apply, Complex.ofReal_neg,
      mul_neg, neg_smul, add_neg_cancel]
  obtain ⟨d, hd⟩ := H1.ae_eq_const_of_gradient_eq_zero (isConnected_ball (x := p) hr) v hv
  have hval : (H1.value V v : Point → ℂ) =ᵐ[volume.restrict (V : Set Point)]
      (Ω : Set Point).indicator (fun _ => c) := by
    rw [value_mulPlaneWaveH1]
    filter_upwards [mulPlaneWaveL2_ae (-K) (H1.value V w), hw] with x hx hy
    rw [hx, hy]
    by_cases h' : x ∈ (Ω : Set Point)
    · rw [indicator_of_mem h', indicator_of_mem h']
      calc
        _ = c * (planeWave K x * planeWave (-K) x) := by ring
        _ = _ := by rw [planeWave_mul_neg, mul_one]
    · rw [indicator_of_notMem h', indicator_of_notMem h', mul_zero]
  have hc (U : Set Point) (hU : IsOpen U) (hne : U.Nonempty) (hsub : U ⊆ (V : Set Point)) (a : ℂ)
      (he : EqOn ((Ω : Set Point).indicator (fun _ => c)) (fun _ => a) U) : d = a := by
    have hEq : (fun _ : Point => d) =ᵐ[volume.restrict U] fun _ => a := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hd, ae_restrict_of_ae_restrict_of_subset hsub hval,
        ae_restrict_mem hU.measurableSet] with x hx hy hz
      exact hx.symm.trans (hy.trans (he hz))
    obtain ⟨x, hx⟩ := hne
    exact Measure.eqOn_open_of_ae_eq hEq hU continuousOn_const continuousOn_const hx
  have hd₀ := hc ((V : Set Point) ∩ (C : Set Point)) (V.isOpen.inter hCo) hVCol inter_subset_left 0
    (fun _ hx => indicator_of_notMem (fun he => hCsub hx.2 (subset_closure he)) _)
  have hdc := hc ((V : Set Point) ∩ (Ω : Set Point)) (V.isOpen.inter Ω.isOpen) hVΩ inter_subset_left c
    (fun _ hx => indicator_of_mem hx.2 _)
  exact hdc.symm.trans hd₀

theorem componentWaveLiftH1_coefficient_eq_zero (hΩ : IsAdmissible Ω) [Fintype (exteriorComponents (Ω : Set Point))]
    (χ : ComponentCutoffs (Ω : Set Point)) (outer : exteriorComponents (Ω : Set Point))
    (K : Point) (c : exteriorComponents (Ω : Set Point) → ℂ) (h : componentWaveLiftH1 χ outer c K hΩ.2.2.1 ∈ H10 Ω) :
    c = 0 := by
  funext C
  obtain ⟨p, hp⟩ := frontier_exteriorComponent_nonempty hΩ.2.1.nonempty C.property
  exact coefficient_eq_zero_of_componentTrace hΩ (contDiff_componentWaveLift χ outer c K) h C hp K (c C)
    (componentWaveLift_eventuallyEq_on_frontier χ outer C c K hp)

end PlanarEigenvalueComparison
