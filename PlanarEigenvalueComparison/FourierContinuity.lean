module

public import PlanarEigenvalueComparison.FourierTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quantitative Fourier continuity on a bounded domain -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped InnerProductSpace Topology

namespace PlanarEigenvalueComparison

theorem norm_planeWave_sub_le (K L x : Point) :
    ‖planeWave K x - planeWave L x‖ ≤ ‖K - L‖ * ‖x‖ := by
  have hmult : planeWave K x = planeWave (K - L) x * planeWave L x := by
    simp only [planeWave, ← Complex.exp_add, inner_sub_left, Complex.ofReal_sub]
    congr 1
    ring
  have he : planeWave K x - planeWave L x = (planeWave (K - L) x - 1) * planeWave L x := by
    rw [hmult, sub_mul, one_mul]
  rw [he, norm_mul, norm_planeWave, mul_one, planeWave]
  have hsin : |Real.sin (⟪K - L, x⟫_ℝ / 2)| ≤ |⟪K - L, x⟫_ℝ / 2| := Real.abs_sin_le_abs
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs]
  have hle : 2 * |Real.sin (⟪K - L, x⟫_ℝ / 2)| ≤ |⟪K - L, x⟫_ℝ| := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsin
    linarith
  exact hle.trans (abs_real_inner_le_norm _ _)

theorem fourierOfDomain_eq_setIntegral {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    (u : L2 Ω) (η : Point) : fourierOfDomain u η =
      ∫ x in (Ω : Set Point), star (planeWave ((2 * Real.pi) • η) x) * u x := by
  rw [fourierOfDomain_eq_inner_planeWave hb, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [value_planeWaveH1_ae hb ((2 * Real.pi) • η)] with x hx
  simp only [RCLike.inner_apply, Complex.star_def, hx]
  exact mul_comm _ _

set_option maxHeartbeats 1100000 in
/-- The Fourier integral of a square-integrable function on a bounded set
is Lipschitz as a function of frequency. -/
theorem exists_fourierOfDomain_lipschitz_bound {Ω : Opens Point}
    (hb : Bornology.IsBounded (Ω : Set Point)) (u : L2 Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ζ : Point, ‖fourierOfDomain u η - fourierOfDomain u ζ‖ ≤ C * ‖η - ζ‖ := by
  let c := 2 * Real.pi
  have hc : 0 ≤ c := mul_nonneg (by norm_num) Real.pi_pos.le
  obtain ⟨R, hR, hsub⟩ := hb.subset_closedBall_lt 0 (0 : Point)
  have hu : Integrable (u : Point → ℂ) (volume.restrict (Ω : Set Point)) :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).mp (integrable_domain_indicator hb u)
  let I := ∫ x in (Ω : Set Point), ‖u x‖
  let C := c * R * I
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  refine ⟨C, by positivity, fun η ζ => ?_⟩
  let f (ξ x : Point) := star (planeWave (c • ξ) x) * u x
  have hFi (ξ : Point) : Integrable (f ξ) (volume.restrict (Ω : Set Point)) := by
    apply hu.norm.mono' (((contDiff_planeWave (c • ξ)).continuous.star.aestronglyMeasurable).mul hu.1)
    filter_upwards with x
    simp [norm_planeWave]
  have hRep (ξ : Point) : fourierOfDomain u ξ = ∫ x in (Ω : Set Point), f ξ x := fourierOfDomain_eq_setIntegral hb u ξ
  have hNorm (x : Point) (hx : x ∈ (Ω : Set Point)) : ‖f η x - f ζ x‖ ≤ (c * R * ‖η - ζ‖) * ‖u x‖ := by
    have hx' : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hsub hx
    have he : ‖c • η - c • ζ‖ = c * ‖η - ζ‖ := by rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc]
    change ‖star (planeWave (c • η) x) * u x - star (planeWave (c • ζ) x) * u x‖ ≤ _
    rw [← sub_mul, norm_mul, ← star_sub, norm_star]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      ‖planeWave (c • η) x - planeWave (c • ζ) x‖ ≤ ‖c • η - c • ζ‖ * ‖x‖ := norm_planeWave_sub_le _ _ _
      _ ≤ (c * ‖η - ζ‖) * R := by rw [he]; exact mul_le_mul_of_nonneg_left hx' (by positivity)
      _ = c * R * ‖η - ζ‖ := by ring
  rw [hRep η, hRep ζ, ← integral_sub (hFi η) (hFi ζ)]
  apply (norm_integral_le_integral_norm _).trans
  have hM := integral_mono_ae ((hFi η).sub (hFi ζ)).norm (hu.norm.const_mul (c * R * ‖η - ζ‖))
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono hNorm)
  calc
    _ ≤ ∫ x in (Ω : Set Point), (c * R * ‖η - ζ‖) * ‖u x‖ := hM
    _ = C * ‖η - ζ‖ := by rw [integral_const_mul]; dsimp [C, I]; ring

set_option maxHeartbeats 1150000 in
theorem continuous_value_planeWaveH1 {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point)) :
    Continuous (fun K => H1.value Ω (planeWaveH1 hb K)) := by
  obtain ⟨R, hR, hsub⟩ := hb.subset_closedBall_lt 0 (0 : Point)
  let m := (volume : Measure Point).real (Ω : Set Point)
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  let C : NNReal := ⟨R * Real.sqrt m, by positivity⟩
  apply (LipschitzWith.of_dist_le_mul (K := C) ?_).continuous
  intro K L
  let u := H1.value Ω (planeWaveH1 hb K)
  let v := H1.value Ω (planeWaveH1 hb L)
  let a := R * ‖K - L‖
  have ha : 0 ≤ a := by positivity
  have hav : ∀ᵐ x ∂volume.restrict (Ω : Set Point), ‖(u - v) x‖ ≤ a := by
    filter_upwards [Lp.coeFn_sub u v, value_planeWaveH1_ae hb K, value_planeWaveH1_ae hb L,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hu hv hxΩ
    rw [hx, Pi.sub_apply, hu, hv]
    have hr : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hsub hxΩ
    apply (norm_planeWave_sub_le K L x).trans
    calc
      ‖K - L‖ * ‖x‖ ≤ ‖K - L‖ * R := mul_le_mul_of_nonneg_left hr (norm_nonneg _)
      _ = a := mul_comm _ _
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set Point)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top⟩
  have hInt : Integrable (fun x => ‖(u - v) x‖ ^ 2) (volume.restrict (Ω : Set Point)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (u - v))).mp (Lp.memLp (u - v))
  have hsq : ‖u - v‖ ^ 2 ≤ (C * ‖K - L‖) ^ 2 := by
    rw [← integral_sq_norm_L2]
    have hle := integral_mono_ae hInt (integrable_const (a ^ 2))
      (hav.mono fun _ h => pow_le_pow_left₀ (norm_nonneg _) h 2)
    rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at hle
    change _ ≤ (R * Real.sqrt m * ‖K - L‖) ^ 2
    convert hle using 1
    simp only [a, mul_pow, Real.sq_sqrt hm]
    ring
  simpa only [dist_eq_norm] using (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Joint continuity of the inner products of feature vectors implies
their continuity in the Hilbert norm. -/
theorem continuous_of_continuous_inner_pairs {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {u : X → E}
    (h : Continuous (fun p : X × X => ⟪u p.1, u p.2⟫_ℂ)) : Continuous u := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hd : Continuous (fun y : X => ⟪u y, u y⟫_ℂ) := h.comp (continuous_id.prodMk continuous_id)
  have hm : Continuous (fun y : X => ⟪u y, u x⟫_ℂ) := h.comp (continuous_id.prodMk continuous_const)
  have hn : Continuous (fun y : X => ‖u y‖ ^ 2) :=
    (Complex.continuous_re.comp hd).congr fun y => (norm_sq_eq_re_inner (𝕜 := ℂ) (u y)).symm
  have hc : Continuous (fun y : X => ‖u y - u x‖ ^ 2) := by
    refine ((hn.sub ((continuous_const (y := (2 : ℝ))).mul (Complex.continuous_re.comp hm))).add
      (continuous_const (y := ‖u x‖ ^ 2))).congr ?_
    intro y
    exact (norm_sub_sq (𝕜 := ℂ) (u y) (u x)).symm
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have ht := ((Real.continuous_sqrt.comp hc).continuousAt (x := x)).tendsto
  have he : (fun y : X => Real.sqrt (‖u y - u x‖ ^ 2)) = fun y => ‖u y - u x‖ :=
    funext fun _ => Real.sqrt_sq (norm_nonneg _)
  change Tendsto (fun y : X => Real.sqrt (‖u y - u x‖ ^ 2)) (𝓝 x)
    (𝓝 (Real.sqrt (‖u x - u x‖ ^ 2))) at ht
  rw [he, Real.sqrt_sq (norm_nonneg _), sub_self, norm_zero] at ht
  exact ht

end PlanarEigenvalueComparison
