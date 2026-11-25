module

public import PlanarEigenvalueComparison.PlaneWaves
public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.Ring

/-! # Fourier transforms of functions on the domain -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Set TopologicalSpace
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace PlanarEigenvalueComparison

theorem continuous_fourier_integral {f : Point → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf

private theorem integral_fourier_mul_swap {f g : Point → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, g x * 𝓕 f x) = ∫ x, 𝓕 g x * f x := by
  have he : (innerₗ Point).flip = innerₗ Point := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simpa only [LinearMap.flip_apply, innerₗ_apply_apply] using (real_inner_comm x y)
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ Point)
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf hg
  have hFourier (w : Point → ℂ) (x : Point) :
      VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ Point) w x = 𝓕 w x :=
    (Real.fourier_eq w x).symm
  simp_rw [he, hFourier, smul_eq_mul] at h
  simpa only [mul_comm] using h

set_option maxHeartbeats 1200000 in
/-- The Plancherel transform of an integrable `L²` function has the classical
Fourier integral as its almost-everywhere representative. -/
theorem fourierLp_ae_eq_fourier_integral (f : Lp (α := Point) ℂ 2) (hf : Integrable (f : Point → ℂ)) :
    (((𝓕 f : Lp ℂ 2 volume) : Point → ℂ)) =ᵐ[(volume : Measure Point)] 𝓕 (f : Point → ℂ) := by
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp (𝓕 f)).locallyIntegrable (by norm_num))
    (continuous_fourier_integral hf).locallyIntegrable
  intro g hg hgcs
  have hgs : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgcs.comp_left rfl
  have hgd : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  let φ : 𝓢(Point, ℂ) := hgs.toSchwartzMap hgd
  have hφ (x : Point) : φ x = (g x : ℂ) := rfl
  have he := congrArg (fun t : 𝓢'(Point, ℂ) => t φ) (Lp.fourier_toTemperedDistribution_eq f)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    SchwartzMap.fourier_coe, smul_eq_mul] at he
  have hswap := integral_fourier_mul_swap hf φ.integrable
  simpa only [hφ, Complex.real_smul] using he.symm.trans hswap.symm

/-- The classical Fourier transform of an integrable `L²` function determines it. -/
theorem lp_eq_zero_of_fourier_integral_eq_zero (f : Lp (α := Point) ℂ 2)
    (hf : Integrable (f : Point → ℂ)) (hzero : ∀ x, 𝓕 (f : Point → ℂ) x = 0) : f = 0 := by
  apply (Lp.fourierTransformₗᵢ Point ℂ).injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [fourierLp_ae_eq_fourier_integral f hf, Lp.coeFn_zero ℂ 2 volume] with x h₁ h₂
  exact h₁.trans ((hzero x).trans h₂.symm)

theorem integrable_domain_indicator {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    (u : L2 Ω) : Integrable ((Ω : Set Point).indicator (u : Point → ℂ)) := by
  rw [integrable_indicator_iff Ω.isOpen.measurableSet]
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set Point)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top⟩
  exact (Lp.memLp u).integrable (by norm_num)

theorem memLp_domain_indicator {Ω : Opens Point} (u : L2 Ω) :
    MemLp ((Ω : Set Point).indicator (u : Point → ℂ)) 2 volume := by
  rw [memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet]
  exact Lp.memLp u

/-- Fourier evaluation of a domain function means Fourier evaluation of its
extension by zero, with Mathlib's `2π` Fourier convention. -/
def fourierOfDomain {Ω : Opens Point} (u : L2 Ω) : Point → ℂ :=
  𝓕 ((Ω : Set Point).indicator (u : Point → ℂ))

theorem continuous_fourierOfDomain {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    (u : L2 Ω) : Continuous (fourierOfDomain u) := continuous_fourier_integral (integrable_domain_indicator hb u)

theorem fourierOfDomain_eq_inner_planeWave {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    (u : L2 Ω) (η : Point) : fourierOfDomain u η =
      ⟪H1.value Ω (planeWaveH1 hb ((2 * Real.pi) • η)), u⟫_ℂ := by
  have he (x : Point) : Complex.exp ((↑(-2 * Real.pi * ⟪x, η⟫_ℝ) * Complex.I)) =
      star (planeWave ((2 * Real.pi) • η) x) := by
    rw [planeWave, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, real_inner_smul_left, real_inner_comm η x]
    congr 1
    push_cast
    ring
  rw [fourierOfDomain, Real.fourier_eq', MeasureTheory.L2.inner_def]
  simp_rw [he, smul_eq_mul]
  have hInd : (fun x => star (planeWave ((2 * Real.pi) • η) x) * (Ω : Set Point).indicator (u : Point → ℂ) x) =
      (Ω : Set Point).indicator (fun x => star (planeWave ((2 * Real.pi) • η) x) * u x) := by
    funext x
    by_cases hx : x ∈ (Ω : Set Point) <;> simp [hx]
  rw [hInd, integral_indicator Ω.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards [value_planeWaveH1_ae hb ((2 * Real.pi) • η)] with x hx
  simp only [RCLike.inner_apply, Complex.star_def, hx]
  exact mul_comm _ _

theorem eq_zero_of_fourierOfDomain_eq_zero {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    {u : L2 Ω} (hu : ∀ η, fourierOfDomain u η = 0) : u = 0 := by
  let f := (Ω : Set Point).indicator (u : Point → ℂ)
  have hmem := memLp_domain_indicator u
  let U := hmem.toLp f
  have hrep : (U : Point → ℂ) =ᵐ[(volume : Measure Point)] f := hmem.coeFn_toLp
  have hU : U = 0 := lp_eq_zero_of_fourier_integral_eq_zero U
    ((integrable_domain_indicator hb u).congr hrep.symm) (fun η => (Real.fourier_congr_ae hrep η).trans (hu η))
  have hf₀ : f =ᵐ[(volume : Measure Point)] (fun _ : Point => (0 : ℂ)) :=
    hrep.symm.trans (hU ▸ Lp.coeFn_zero ℂ 2 volume)
  apply Lp.ext
  filter_upwards [ae_restrict_of_ae hf₀, ae_restrict_mem Ω.isOpen.measurableSet,
    Lp.coeFn_zero ℂ 2 (volume.restrict (Ω : Set Point))] with x hx hxΩ h0
  change ((Ω : Set Point).indicator (u : Point → ℂ)) x = 0 at hx
  rw [indicator_of_mem hxΩ] at hx
  exact hx.trans h0.symm

theorem disjoint_dirichlet_neumannEigenspace {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    (s : ℝ) : Disjoint (dirichletEigenspace Ω s) (neumannEigenspace Ω s) := by
  rw [Submodule.disjoint_def]
  intro u huD huN
  by_cases hs : s < 0
  · rw [dirichletEigenspace, eigenspace_eq_bot_of_neg _ hs] at huD
    exact huD
  apply H1.value_injective Ω
  rw [map_zero]
  apply eq_zero_of_fourierOfDomain_eq_zero hb
  let c := 2 * Real.pi
  have hc : 0 < c := mul_pos (by norm_num) Real.pi_pos
  let r := Real.sqrt s / c
  let S := Metric.sphere (0 : Point) r
  have hDense : Dense Sᶜ := by
    intro η
    change η ∈ closure (Metric.sphere (0 : Point) r)ᶜ
    rw [closure_compl, interior_sphere', compl_empty]
    exact mem_univ η
  have hF (η : Point) (hη : η ∉ S) : fourierOfDomain (H1.value Ω u) η = 0 := by
    let K := c • η
    have hK : ‖K‖ ^ 2 ≠ s := by
      intro h
      apply hη
      rw [show S = Metric.sphere (0 : Point) r from rfl, Metric.mem_sphere, dist_zero_right]
      have he : (c * ‖η‖) ^ 2 = s := by simpa [K, norm_smul, Real.norm_of_nonneg hc.le] using h
      have heq := congrArg Real.sqrt he
      rw [Real.sqrt_sq (mul_nonneg hc.le (norm_nonneg _))] at heq
      exact (eq_div_iff hc.ne').mpr ((mul_comm _ _).trans heq)
    have hn : helmholtzForm Ω s (planeWaveH1 hb K) u = 0 :=
      huN.2 _ Submodule.mem_top
    have hn' := (helmholtzForm_isSymm Ω s).eq_iff.mp hn
    rw [helmholtzForm_dirichlet_planeWaveH1 hb s K huD.1] at hn'
    have hm : mass Ω u (planeWaveH1 hb K) = 0 :=
      (mul_eq_zero.mp hn').resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hK))
    rw [fourierOfDomain_eq_inner_planeWave hb]
    exact inner_eq_zero_symm.mp hm
  have hclosed : IsClosed {x | fourierOfDomain (H1.value Ω u) x = 0} :=
    isClosed_eq (continuous_fourierOfDomain hb _) continuous_const
  exact fun η => closure_minimal hF hclosed (hDense η)

end PlanarEigenvalueComparison
