module

public import PlanarEigenvalueComparison.PlaneWaveTrace
public import PlanarEigenvalueComparison.ComponentWaveLift
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.Ring

/-! # Realization of componentwise plane-wave boundary traces by smooth lifts -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

set_option maxHeartbeats 1900000 in
/-- A smooth function that locally equals a multiple of a plane wave at
the boundary satisfies the corresponding weak tangential identity. -/
theorem smoothOnBoundedH1_hasPlaneWaveTangentialTrace (hb : Bornology.IsBounded (Ω : Set Point))
    {f : Point → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (K : Point)
    (htrace : ∀ p ∈ frontier (Ω : Set Point), ∃ c : ℂ, f =ᶠ[𝓝 p] fun x => c * planeWave K x) :
    HasPlaneWaveTangentialTrace (smoothOnBoundedH1 hb hf) K := by
  let u := smoothOnBoundedH1 hb hf
  let e (i : Fin 2) : Point := EuclideanSpace.single i 1
  let c (i : Fin 2) : ℂ := Complex.I * (K i : ℂ)
  let g (i : Fin 2) (x : Point) := fderiv ℝ f x (e i)
  let d (i : Fin 2) (x : Point) := g i x - c i • f x
  have hg (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (g i) :=
    (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hd (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (d i) := (hg i).sub (hf.const_smul (c i))
  have hzero (i : Fin 2) (p : Point) (hp : p ∈ frontier (Ω : Set Point)) : d i =ᶠ[𝓝 p] 0 := by
    obtain ⟨z, hz⟩ := htrace p hp
    have hz' : fderiv ℝ f =ᶠ[𝓝 p] fderiv ℝ (fun x => z * planeWave K x) := hz.fderiv
    filter_upwards [hz, hz'] with x hx hDx
    have hWave : fderiv ℝ (fun y => z * planeWave K y) x (e i) = z * (c i * planeWave K x) := by
      rw [show (fun y => z * planeWave K y) = z • planeWave K from rfl,
        fderiv_const_smul (((contDiff_planeWave K).differentiable (by simp)) x) z,
        ContinuousLinearMap.smul_apply, fderiv_planeWave_coordinate]
      rfl
    change fderiv ℝ f x (e i) - c i * f x = 0
    rw [hDx, hWave, hx]
    ring
  let φ (i : Fin 2) := testOfVanishingNearBoundary hb (hd i) (hzero i)
  let a (i : Fin 2) := H1.ofTest (φ i)
  have hφ (i : Fin 2) (x : Point) (hx : x ∈ (Ω : Set Point)) :
      (φ i : Point → ℂ) =ᶠ[𝓝 x] d i :=
    Filter.mem_of_superset (Ω.isOpen.mem_nhds hx) fun _ hy => testOfVanishingNearBoundary_apply hb _ _ hy
  have hval (i : Fin 2) : H1.gradient Ω u i = c i • H1.value Ω u + H1.value Ω (a i) := by
    apply Lp.ext
    have hφv : (H1.value Ω (a i) : Point → ℂ) =ᵐ[volume.restrict (Ω : Set Point)]
        (φ i : Point → ℂ) := (test_memLp (φ i)).coeFn_toLp
    filter_upwards [value_smoothOnBoundedH1_ae hb hf, gradient_smoothOnBoundedH1_ae hb hf i,
      hφv, ae_restrict_mem Ω.isOpen.measurableSet, Lp.coeFn_smul (c i) (H1.value Ω u),
      Lp.coeFn_add (c i • H1.value Ω u) (H1.value Ω (a i))] with x h₀ h₁ h₂ hx hs hm
    rw [h₁, hm, Pi.add_apply, hs, Pi.smul_apply, h₀, h₂, (hφ i x hx).self_of_nhds]
    simp [d, g, e]
  have hD (i j : Fin 2) : (H1.gradient Ω (a i) j : Point → ℂ) =ᵐ[volume.restrict (Ω : Set Point)]
      (fun x => fderiv ℝ (d i) x (e j)) := by
    filter_upwards [(testPartial_memLp (φ i) j).coeFn_toLp, ae_restrict_mem Ω.isOpen.measurableSet] with x h₁ hx
    change (testPartial_memLp (φ i) j).toLp _ x = _
    rw [h₁, (hφ i x hx).fderiv_eq]
  have hcomm : H1.gradient Ω (a 0) 1 - H1.gradient Ω (a 1) 0 =
      c 1 • H1.gradient Ω u 0 - c 0 • H1.gradient Ω u 1 := by
    apply Lp.ext
    filter_upwards [hD 0 1, hD 1 0, gradient_smoothOnBoundedH1_ae hb hf 0, gradient_smoothOnBoundedH1_ae hb hf 1,
      Lp.coeFn_sub (H1.gradient Ω (a 0) 1) (H1.gradient Ω (a 1) 0),
      Lp.coeFn_sub (c 1 • H1.gradient Ω u 0) (c 0 • H1.gradient Ω u 1),
      Lp.coeFn_smul (c 1) (H1.gradient Ω u 0), Lp.coeFn_smul (c 0) (H1.gradient Ω u 1)]
      with x ha hb' hx hy hsub hsub' hc₁ hc₀
    rw [hsub, hsub', Pi.sub_apply, Pi.sub_apply, hc₁, hc₀, Pi.smul_apply, Pi.smul_apply, ha, hb', hx, hy]
    have hd' (i j : Fin 2) : fderiv ℝ (d i) x (e j) = fderiv ℝ (g i) x (e j) - c i • g j x := by
      change fderiv ℝ (g i - c i • f) x (e j) = _
      have hf₀ := (hf.differentiable (by simp)) x
      rw [fderiv_sub (((hg i).differentiable (by simp)) x) (hf₀.const_smul _), fderiv_const_smul hf₀,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
    rw [hd', hd', show fderiv ℝ (g 0) x (e 1) = fderiv ℝ (g 1) x (e 0) from
      fderiv_secondPartial_comm hf x (e 1) (e 0)]
    simp only [smul_eq_mul]
    change _ = c 1 * g 0 x - c 0 * g 1 x
    ring
  exact hasPlaneWaveTangentialTrace_of_derivativeCorrections u K (a 0) (a 1)
    (H1.ofTest_mem_H10 _) (H1.ofTest_mem_H10 _) (hval 0) (hval 1) hcomm

theorem ComponentCutoffs.tangential_zero (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point))
    (C : exteriorComponents (Ω : Set Point)) (u : H1 Ω) : tangentialForm Ω (χ.sobolev Ω C) u = 0 := by
  let f (x : Point) : ℂ := χ.cutoff C x
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := Complex.ofRealCLM.contDiff.comp (χ.smooth C)
  have hE : χ.sobolev Ω C = smoothOnBoundedH1 hΩ.2.2.1 hf := by
    apply H1.value_injective Ω
    exact Lp.ext ((χ.value_sobolev_ae Ω C).trans (value_smoothOnBoundedH1_ae hΩ.2.2.1 hf).symm)
  have ht := smoothOnBoundedH1_hasPlaneWaveTangentialTrace hΩ.2.2.1 hf 0 (fun p hp => by
    obtain ⟨c, hc⟩ := χ.eventually_const_near_frontier hΩ C hp
    exact ⟨c, hc.mono fun y hy => by simp [f, hy, planeWave]⟩) u
  rw [hE]
  simpa using ht

set_option maxHeartbeats 1300000 in
theorem componentWaveLiftH1_tangentialTrace (hΩ : IsAdmissible Ω) [Fintype (exteriorComponents (Ω : Set Point))]
    (χ : ComponentCutoffs (Ω : Set Point)) (outer : exteriorComponents (Ω : Set Point))
    (c : exteriorComponents (Ω : Set Point) → ℂ) (K : Point) :
    HasPlaneWaveTangentialTrace (componentWaveLiftH1 χ outer c K hΩ.2.2.1) K := by
  change HasPlaneWaveTangentialTrace (smoothOnBoundedH1 hΩ.2.2.1 (contDiff_componentWaveLift χ outer c K)) K
  refine smoothOnBoundedH1_hasPlaneWaveTangentialTrace hΩ.2.2.1 _ K ?_
  intro p hp
  obtain ⟨C, hC, hCp⟩ := exists_exteriorComponent_of_mem_frontier hΩ hp
  exact ⟨c ⟨C, hC⟩, componentWaveLift_eventuallyEq_on_frontier χ outer ⟨C, hC⟩ c K hCp⟩

end PlanarEigenvalueComparison
