module

public import PlanarEigenvalueComparison.Sobolev
public import PlanarEigenvalueComparison.Restriction
public import PlanarEigenvalueComparison.PlaneWaves

/-! # Sobolev classes of smooth functions on bounded domains and of compact support -/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace

set_option maxHeartbeats 850000

namespace PlanarEigenvalueComparison

variable {Ω M : Opens Point}

open scoped Distributions Topology

private theorem memLp_smooth_of_bounded (hb : Bornology.IsBounded (Ω : Set Point)) {f : Point → ℂ}
    (hf : Continuous f) : MemLp f 2 (volume.restrict (Ω : Set Point)) := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set Point)) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx =>
    hC x (subset_closure hx))

private theorem continuous_smoothPartial {f : Point → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 2) :
    Continuous (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

/-- A smooth function gives a weak Sobolev function on any bounded domain. -/
def smoothOnBoundedH1 (hb : Bornology.IsBounded (Ω : Set Point)) {f : Point → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : H1 Ω :=
  H1.ofSmooth hf (memLp_smooth_of_bounded hb hf.continuous)
    (fun i => memLp_smooth_of_bounded hb (continuous_smoothPartial hf i))

theorem value_smoothOnBoundedH1_ae (hb : Bornology.IsBounded (Ω : Set Point)) {f : Point → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : H1.value Ω (smoothOnBoundedH1 hb hf) =ᵐ[volume.restrict (Ω : Set Point)] f :=
  (memLp_smooth_of_bounded hb hf.continuous).coeFn_toLp

theorem gradient_smoothOnBoundedH1_ae (hb : Bornology.IsBounded (Ω : Set Point)) {f : Point → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 2) :
    H1.gradient Ω (smoothOnBoundedH1 hb hf) i =ᵐ[volume.restrict (Ω : Set Point)]
      fun x => fderiv ℝ f x (EuclideanSpace.single i 1) :=
  (memLp_smooth_of_bounded hb (continuous_smoothPartial hf i)).coeFn_toLp

private theorem memLp_smooth_of_compactSupport {f : Point → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    MemLp f 2 (volume.restrict (Ω : Set Point)) :=
  (hf.memLp_of_hasCompactSupport (μ := (volume : Measure Point)) hc).restrict _

private theorem memLp_smoothPartial_of_compactSupport {f : Point → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (i : Fin 2) :
    MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) 2 (volume.restrict (Ω : Set Point)) := by
  let φ : 𝓓((⊤ : Opens Point), ℂ) := ⟨f, hf, hc, subset_univ _⟩
  exact (testPartial_memLp φ i).mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)

/-- A globally smooth compactly supported function, as a Sobolev class. -/
def compactSmoothH1 (Ω : Opens Point) {f : Point → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) : H1 Ω :=
  H1.ofSmooth hf (memLp_smooth_of_compactSupport hf.continuous hc) (memLp_smoothPartial_of_compactSupport hf hc)

theorem value_compactSmoothH1_ae (Ω : Opens Point) {f : Point → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    H1.value Ω (compactSmoothH1 Ω hf hc) =ᵐ[volume.restrict (Ω : Set Point)] f :=
  (memLp_smooth_of_compactSupport hf.continuous hc).coeFn_toLp

theorem gradient_compactSmoothH1_ae (Ω : Opens Point) {f : Point → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (i : Fin 2) : H1.gradient Ω (compactSmoothH1 Ω hf hc) i =ᵐ[volume.restrict (Ω : Set Point)]
      fun x => fderiv ℝ f x (EuclideanSpace.single i 1) :=
  (memLp_smoothPartial_of_compactSupport hf hc i).coeFn_toLp

theorem restrictH1_compactSmoothH1 (hΩ : Ω ≤ M) {f : Point → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) : restrictH1 hΩ (compactSmoothH1 M hf hc) = compactSmoothH1 Ω hf hc := by
  apply H1.value_injective Ω
  rw [value_restrictH1]
  apply Lp.ext
  exact ((restrictL2_ae hΩ _).trans (ae_restrict_of_ae_restrict_of_subset hΩ (value_compactSmoothH1_ae M hf hc))).trans
    (value_compactSmoothH1_ae Ω hf hc).symm

theorem restrictH1_smoothOnBoundedH1 (hΩ : Ω ≤ M) (hb : Bornology.IsBounded (M : Set Point))
    (hc : Bornology.IsBounded (Ω : Set Point)) {f : Point → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    restrictH1 hΩ (smoothOnBoundedH1 hb hf) = smoothOnBoundedH1 hc hf := by
  apply H1.value_injective Ω
  rw [value_restrictH1]
  apply Lp.ext
  exact ((restrictL2_ae hΩ _).trans (ae_restrict_of_ae_restrict_of_subset hΩ (value_smoothOnBoundedH1_ae hb hf))).trans
    (value_smoothOnBoundedH1_ae hc hf).symm

end PlanarEigenvalueComparison
