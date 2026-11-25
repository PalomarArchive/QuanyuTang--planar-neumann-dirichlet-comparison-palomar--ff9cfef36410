module

public import PlanarEigenvalueComparison.FourierContinuity
public import PlanarEigenvalueComparison.GeometricKernel
public import PlanarEigenvalueComparison.Resolvent

/-! # The Fourier–resolvent kernel -/

@[expose] public noncomputable section

open Set TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

/-- The kernel formed from the weak Dirichlet resolvent and the geometric
plane-wave mass term. The frequency arguments are angular frequencies. -/
def fourierResolventKernel {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    (s : ℝ) (K L : Point) : ℂ :=
  let u := H1.value Ω (planeWaveH1 hb K)
  let v := H1.value Ω (planeWaveH1 hb L)
  ⟪u, dirichletResolventOnValues Ω s v⟫_ℂ + geometricKernel s K L * ⟪u, v⟫_ℂ

theorem continuousOn_fourierResolventKernel {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    (s : ℝ) : ContinuousOn (fun p : Point × Point => fourierResolventKernel hb s p.1 p.2)
      (frequencyDisk s ×ˢ frequencyDisk s) := by
  let D := frequencyDisk s ×ˢ frequencyDisk s
  let e : Point → L2 Ω := fun K => H1.value Ω (planeWaveH1 hb K)
  have h₁ : Continuous (fun p : Point × Point => e p.1) := (continuous_value_planeWaveH1 hb).comp continuous_fst
  have h₂ : Continuous (fun p : Point × Point => e p.2) := (continuous_value_planeWaveH1 hb).comp continuous_snd
  have hR : Continuous (fun p : Point × Point => ⟪e p.1, dirichletResolventOnValues Ω s (e p.2)⟫_ℂ) :=
    h₁.inner ((dirichletResolventOnValues Ω s).continuous.comp h₂)
  have hmass : ContinuousOn (fun p : Point × Point => ⟪e p.1, e p.2⟫_ℂ) D := (h₁.inner h₂).continuousOn
  have hden : Continuous (fun p : Point × Point => s - ⟪p.1, p.2⟫_ℝ) :=
    continuous_const.sub (continuous_fst.inner continuous_snd)
  have hgeom : ContinuousOn (fun p : Point × Point => geometricKernel s p.1 p.2) D := by
    have h := hden.continuousOn.inv₀ (s := D) fun p hp =>
      (sub_pos.mpr ((le_abs_self _).trans_lt (abs_inner_lt_of_mem_frequencyDisk hp.1 hp.2))).ne'
    exact Complex.continuous_ofReal.comp_continuousOn h
  exact hR.continuousOn.add (hgeom.mul hmass)

end PlanarEigenvalueComparison
