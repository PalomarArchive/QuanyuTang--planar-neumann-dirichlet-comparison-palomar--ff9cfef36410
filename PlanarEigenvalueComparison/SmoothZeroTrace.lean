module

public import PlanarEigenvalueComparison.SmoothSobolev
public import PlanarEigenvalueComparison.BoundaryCutoffs

/-! # Linear operations and the zero trace of smooth Sobolev classes -/

public noncomputable section

set_option maxSynthPendingDepth 5
set_option maxHeartbeats 1100000

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

theorem add_smoothOnBoundedH1 (hb : Bornology.IsBounded (Ω : Set Point)) {f g : Point → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    smoothOnBoundedH1 hb hf + smoothOnBoundedH1 hb hg = smoothOnBoundedH1 hb (hf.add hg) := by
  apply H1.value_injective Ω
  rw [map_add]
  apply Lp.ext
  filter_upwards [value_smoothOnBoundedH1_ae hb hf, value_smoothOnBoundedH1_ae hb hg,
    value_smoothOnBoundedH1_ae hb (hf.add hg),
    Lp.coeFn_add (H1.value Ω (smoothOnBoundedH1 hb hf)) (H1.value Ω (smoothOnBoundedH1 hb hg))] with x h₁ h₂ h₃ h₄
  rw [h₄, Pi.add_apply, show H1.value Ω (smoothOnBoundedH1 hb hf) x = _ from h₁,
    show H1.value Ω (smoothOnBoundedH1 hb hg) x = _ from h₂, h₃]

theorem smul_smoothOnBoundedH1 (hb : Bornology.IsBounded (Ω : Set Point)) {f : Point → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℂ) :
    c • smoothOnBoundedH1 hb hf = smoothOnBoundedH1 hb (contDiff_const.mul hf : ContDiff ℝ (⊤ : ℕ∞) (fun x => c * f x)) := by
  apply H1.value_injective Ω
  rw [map_smul]
  apply Lp.ext
  filter_upwards [value_smoothOnBoundedH1_ae hb hf,
    value_smoothOnBoundedH1_ae hb (contDiff_const.mul hf : ContDiff ℝ (⊤ : ℕ∞) (fun x => c * f x)),
    Lp.coeFn_smul c (H1.value Ω (smoothOnBoundedH1 hb hf))] with x h₁ h₂ h₃
  rw [h₃, Pi.smul_apply, show H1.value Ω (smoothOnBoundedH1 hb hf) x = _ from h₁, h₂]
  rfl

theorem planeWaveH1_eq_smoothOnBoundedH1 (hb : Bornology.IsBounded (Ω : Set Point)) (K : Point) :
    planeWaveH1 hb K = smoothOnBoundedH1 hb (contDiff_planeWave K) := by
  apply H1.value_injective Ω
  exact Lp.ext ((value_planeWaveH1_ae hb K).trans (value_smoothOnBoundedH1_ae hb (contDiff_planeWave K)).symm)

theorem smoothOnBoundedH1_mem_H10_of_vanishing (hb : Bornology.IsBounded (Ω : Set Point)) {f : Point → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hzero : ∀ p ∈ frontier (Ω : Set Point), f =ᶠ[𝓝 p] 0) :
    smoothOnBoundedH1 hb hf ∈ H10 Ω := by
  let φ := testOfVanishingNearBoundary hb hf hzero
  suffices he : smoothOnBoundedH1 hb hf = H1.ofTest φ from he.symm ▸ H1.ofTest_mem_H10 φ
  apply H1.value_injective Ω
  rw [H1.value_ofTest]
  apply Lp.ext
  filter_upwards [value_smoothOnBoundedH1_ae hb hf, (test_memLp φ).coeFn_toLp, ae_restrict_mem Ω.isOpen.measurableSet]
    with x hx hy hz
  rw [hx, hy, testOfVanishingNearBoundary_apply _ _ _ hz]

theorem sub_smoothOnBoundedH1 (hb : Bornology.IsBounded (Ω : Set Point)) {f g : Point → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    smoothOnBoundedH1 hb hf - smoothOnBoundedH1 hb hg = smoothOnBoundedH1 hb (hf.sub hg) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ (smoothOnBoundedH1 hb hg), smul_smoothOnBoundedH1,
    add_smoothOnBoundedH1]
  apply H1.value_injective Ω
  apply Lp.ext
  have hg' : ContDiff ℝ (⊤ : ℕ∞) (fun x => (-1 : ℂ) * g x) := contDiff_const.mul hg
  filter_upwards [value_smoothOnBoundedH1_ae hb (hf.add hg'), value_smoothOnBoundedH1_ae hb (hf.sub hg)] with x hx hy
  rw [hx, hy]
  simp [sub_eq_add_neg]

end PlanarEigenvalueComparison
