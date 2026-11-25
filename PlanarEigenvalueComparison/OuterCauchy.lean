module

public import PlanarEigenvalueComparison.AmbientHelmholtz
public import PlanarEigenvalueComparison.ComponentCutoffs
public import PlanarEigenvalueComparison.HelmholtzRegularity
public import PlanarEigenvalueComparison.SobolevMultiplier

/-! # Cauchy uniqueness on an exterior boundary component -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions InnerProductSpace Topology

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

/-- A component cutoff applied to a weak Sobolev function. -/
def cutComponent (χ : ComponentCutoffs (Ω : Set Point)) (C : exteriorComponents (Ω : Set Point)) : H1 Ω →L[ℂ] H1 Ω :=
  mulRealH1 (χ.smooth C) (realSobolevCoefficientBound_of_compactSupport (χ.smooth C) (χ.compact C))

theorem cutComponent_mem_H10 (χ : ComponentCutoffs (Ω : Set Point)) (C : exteriorComponents (Ω : Set Point))
    {u : H1 Ω} (hu : u ∈ H10 Ω) : cutComponent χ C u ∈ H10 Ω := mulRealH1_mem_H10 _ _ hu

theorem value_cutComponent_ae (χ : ComponentCutoffs (Ω : Set Point)) (C : exteriorComponents (Ω : Set Point)) (u : H1 Ω) :
    H1.value Ω (cutComponent χ C u) =ᵐ[volume.restrict (Ω : Set Point)]
      fun x => (χ.cutoff C x : ℂ) * H1.value Ω u x := value_mulRealH1 _ _ u

theorem gradient_cutComponent_ae (χ : ComponentCutoffs (Ω : Set Point)) (C : exteriorComponents (Ω : Set Point))
    (u : H1 Ω) (i : Fin 2) : H1.gradient Ω (cutComponent χ C u) i =ᵐ[volume.restrict (Ω : Set Point)] fun x =>
      (χ.cutoff C x : ℂ) * H1.gradient Ω u i x +
        (fderiv ℝ (χ.cutoff C) x (EuclideanSpace.single i 1) : ℂ) * H1.value Ω u x := gradient_mulRealH1 _ _ u i

theorem cutComponent_smoothOnBoundedH1 (χ : ComponentCutoffs (Ω : Set Point)) (C : exteriorComponents (Ω : Set Point))
    (hb : Bornology.IsBounded (Ω : Set Point)) {f : Point → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    cutComponent χ C (smoothOnBoundedH1 hb hf) =
      smoothOnBoundedH1 hb ((Complex.ofRealCLM.contDiff.comp (χ.smooth C)).mul hf) := by
  apply H1.value_injective Ω
  apply Lp.ext
  filter_upwards [value_cutComponent_ae χ C (smoothOnBoundedH1 hb hf), value_smoothOnBoundedH1_ae hb hf,
    value_smoothOnBoundedH1_ae hb ((Complex.ofRealCLM.contDiff.comp (χ.smooth C)).mul hf)] with x hx hy hz
  exact hx.trans (by rw [hy]; exact hz.symm)

theorem mem_helmholtzSolutions_of_test {V : Opens Point} {s : ℝ} {u : H1 V}
    (h : ∀ φ : 𝓓(V, ℂ), helmholtzForm V s (H1.ofTest φ) u = 0) : u ∈ helmholtzSolutions V s := by
  let q := helmholtzForm V s
  let L : H1 V →ₛₗ[starRingEnd ℂ] ℂ := q.flip u
  have hc : Continuous L := by
    change Continuous (fun v => q v u)
    change Continuous (fun v => energy V v u - (s : ℂ) * mass V v u)
    exact ((H1.gradient V).continuous.inner continuous_const).sub
      (continuous_const.mul ((H1.value V).continuous.inner continuous_const))
  have hL : IsClosed (L.ker : Set (H1 V)) := isClosed_eq hc continuous_const
  have hS : Submodule.span ℂ (range (H1.ofTest (Ω := V))) ≤ L.ker :=
    Submodule.span_le.mpr fun _ ⟨φ, hφ⟩ => hφ ▸ h φ
  intro v hv
  exact closure_minimal hS hL hv

private theorem derivative_cutoff_eq_zero_of_eq_one_on {f : Point → ℝ} {U : Set Point}
    (hU : IsOpen U) (hf : EqOn f 1 U) {x : Point} (hx : x ∈ U) (i : Fin 2) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = 0 := by
  have he : f =ᶠ[𝓝 x] 1 := Filter.mem_of_superset (hU.mem_nhds hx) hf
  rw [he.fderiv_eq]
  change fderiv ℝ (fun _ : Point => (1 : ℝ)) x (EuclideanSpace.single i 1) = 0
  rw [fderiv_const_apply, zero_apply]

set_option maxHeartbeats 2550000 in
private theorem helmholtzForm_cutComponent_eq_of_test {V : Opens Point}
    (χ : ComponentCutoffs (Ω : Set Point)) (C : exteriorComponents (Ω : Set Point))
    (hχ : EqOn (χ.cutoff C) 1 (V : Set Point)) (s : ℝ) (u : H1 Ω) (φ : 𝓓(V, ℂ)) :
    helmholtzForm Ω s (compactSmoothH1 Ω φ.contDiff φ.hasCompactSupport) (cutComponent χ C u) =
      helmholtzForm Ω s (compactSmoothH1 Ω φ.contDiff φ.hasCompactSupport) u := by
  let v := compactSmoothH1 Ω φ.contDiff φ.hasCompactSupport
  let w := cutComponent χ C u
  have hm : mass Ω v w = mass Ω v u := by
    rw [mass_apply, mass_apply, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [value_compactSmoothH1_ae Ω φ.contDiff φ.hasCompactSupport, value_cutComponent_ae χ C u] with x hx hW
    rw [show H1.value Ω v x = φ x from hx]
    by_cases h : x ∈ (V : Set Point)
    · rw [show H1.value Ω w x = H1.value Ω u x by rw [hW, hχ h, Pi.one_apply, Complex.ofReal_one, one_mul]]
    · simp only [φ.zero_on_compl h, Pi.zero_apply, inner_zero_left]
  have he : energy Ω v w = energy Ω v u := by
    rw [energy_apply, energy_apply, PiLp.inner_apply, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [gradient_compactSmoothH1_ae Ω φ.contDiff φ.hasCompactSupport i,
      gradient_cutComponent_ae χ C u i] with x hx hW
    rw [show H1.gradient Ω v i x = _ from hx]
    by_cases h : x ∈ (V : Set Point)
    · rw [show H1.gradient Ω w i x = H1.gradient Ω u i x by
        rw [hW, hχ h, Pi.one_apply, Complex.ofReal_one, one_mul, derivative_cutoff_eq_zero_of_eq_one_on V.isOpen hχ h,
          Complex.ofReal_zero, zero_mul, add_zero]]
    · rw [fderiv_of_notMem_tsupport ℝ (fun hz => h (φ.tsupport_subset hz)), zero_apply, inner_zero_left, inner_zero_left]
  change energy Ω v w - (s : ℂ) * mass Ω v w = energy Ω v u - (s : ℂ) * mass Ω v u
  rw [hm, he]

set_option maxHeartbeats 3100000 in
/-- A weak Neumann eigenfunction with zero trace on any entire exterior
component vanishes. Zero trace is expressed by the cutoff lying in `H¹₀`. -/
theorem eq_zero_of_component_cauchy (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point))
    (C : exteriorComponents (Ω : Set Point)) {s : ℝ} (hs : 0 ≤ s) {u : H1 Ω}
    (hu : u ∈ neumannEigenspace Ω s) (hzero : cutComponent χ C u ∈ H10 Ω) : u = 0 := by
  obtain ⟨p, hp⟩ := frontier_exteriorComponent_nonempty hΩ.2.1.nonempty C.property
  obtain ⟨r, hr, hχ⟩ := Metric.mem_nhds_iff.mp (χ.near_frontier C p hp)
  let V : Opens Point := ⟨ball p r, isOpen_ball⟩
  let M : Opens Point := ⊤
  let hΩM : Ω ≤ M := le_top
  let hVM : V ≤ M := le_top
  let Z : H10 Ω := ⟨cutComponent χ C u, hzero⟩
  let w := restrictH1 hVM (extendH10 hΩM Z : H1 M)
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
  have hw : w ∈ helmholtzSolutions V s := by
    apply mem_helmholtzSolutions_of_test
    intro φ
    let f : H10 V := ⟨H1.ofTest φ, H1.ofTest_mem_H10 φ⟩
    let F := (extendH10 hVM f : H1 M)
    have h₁ := helmholtzForm_extendH10_left hVM s f (extendH10 hΩM Z : H1 M)
    have h₂ := congrArg (starRingEnd ℂ) (helmholtzForm_extendH10_left hΩM s Z F)
    rw [(helmholtzForm_isSymm M s).eq, (helmholtzForm_isSymm Ω s).eq] at h₂
    have hF : F = compactSmoothH1 M φ.contDiff φ.hasCompactSupport := by
      rw [show F = H1.ofTest (enlargeTest hVM φ) from extendH10_ofTest_coe hVM φ]
      apply H1.value_injective M
      rw [H1.value_ofTest]
      apply Lp.ext
      exact (test_memLp (enlargeTest hVM φ)).coeFn_toLp.trans
        (value_compactSmoothH1_ae M φ.contDiff φ.hasCompactSupport).symm
    have he : restrictH1 hΩM F = compactSmoothH1 Ω φ.contDiff φ.hasCompactSupport := by
      rw [hF]
      exact restrictH1_compactSmoothH1 hΩM _ _
    change helmholtzForm V s f w = 0
    rw [← h₁, show (extendH10 hVM f : H1 M) = F from rfl, h₂, he]
    change helmholtzForm Ω s (compactSmoothH1 Ω φ.contDiff φ.hasCompactSupport) (cutComponent χ C u) = 0
    rw [helmholtzForm_cutComponent_eq_of_test χ C (show EqOn (χ.cutoff C) 1 (V : Set Point) from hχ)]
    exact hu.2 _ Submodule.mem_top
  have hwv := value_restrict_extendH10_ae hΩM hVM Z
  have hwe : (H1.value V w : Point → ℂ) =ᵐ[volume.restrict ((V : Set Point) ∩ (C : Set Point))] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hwv,
      ae_restrict_mem (V.isOpen.inter hCo).measurableSet] with x hx hxc
    exact hx.trans (indicator_of_notMem (fun h => hCsub hxc.2 (subset_closure h)) _)
  have hw₀ := eq_zero_of_helmholtzRep_eq_zero_on_open (isConnected_ball (x := p) hr)
    (isBounded_ball (x := p) (r := r)) hs hw (V.isOpen.inter hCo) hVCol inter_subset_left hwe
  have heq : (H1.value Ω u : Point → ℂ) =ᵐ[volume.restrict ((V : Set Point) ∩ (Ω : Set Point))] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hwv,
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (value_cutComponent_ae χ C u),
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (Lp.coeFn_zero ℂ 2 (volume.restrict (V : Set Point))),
      ae_restrict_mem (V.isOpen.inter Ω.isOpen).measurableSet] with x hx hy h0 hxVΩ
    rw [indicator_of_mem hxVΩ.2, show H1.value Ω (Z : H1 Ω) x = _ from hy, hχ hxVΩ.1,
      Pi.one_apply, Complex.ofReal_one, one_mul] at hx
    change H1.value V w x = H1.value Ω u x at hx
    rw [hw₀, map_zero] at hx
    exact hx.symm.trans h0
  exact eq_zero_of_helmholtzRep_eq_zero_on_open hΩ.2.1 hΩ.2.2.1 hs
    (fun v _ => hu.2 v Submodule.mem_top) (V.isOpen.inter Ω.isOpen) hVΩ inter_subset_right heq

end PlanarEigenvalueComparison
