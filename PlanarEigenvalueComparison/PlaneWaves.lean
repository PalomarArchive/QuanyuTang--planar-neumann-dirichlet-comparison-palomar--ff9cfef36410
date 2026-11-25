module

public import PlanarEigenvalueComparison.Laplacian
import PlanarEigenvalueComparison.WeakTests
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # Plane waves in the weak Sobolev space -/

@[expose] public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

/-- The plane wave with frequency `K`, in the convention `exp(i K ⋅ x)`. -/
def planeWave (K x : Point) : ℂ := Complex.exp (Complex.I * (⟪K, x⟫_ℝ : ℂ))

private def phase (K : Point) : Point →L[ℝ] ℂ :=
  (Complex.I • Complex.ofRealCLM).comp (innerSL ℝ K)

theorem contDiff_planeWave (K : Point) : ContDiff ℝ (⊤ : ℕ∞) (planeWave K) :=
  (phase K).contDiff.cexp

theorem norm_planeWave (K x : Point) : ‖planeWave K x‖ = 1 := by
  rw [planeWave, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem fderiv_planeWave_coordinate (K x : Point) (i : Fin 2) :
    fderiv ℝ (planeWave K) x (EuclideanSpace.single i 1) =
      (Complex.I * (K i : ℂ)) * planeWave K x := by
  have h : HasFDerivAt (planeWave K) (planeWave K x • phase K) x := (phase K).hasFDerivAt.cexp
  rw [h.fderiv]
  change planeWave K x * (Complex.I * (⟪K, EuclideanSpace.single i 1⟫_ℝ : ℂ)) = _
  simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
  ring

theorem memLp_planeWave {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point)) (K : Point) :
    MemLp (planeWave K) 2 (volume.restrict (Ω : Set Point)) := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set Point)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact MemLp.of_bound (contDiff_planeWave K).continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun x => (norm_planeWave K x).le)

theorem memLp_partial_planeWave {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    (K : Point) (i : Fin 2) : MemLp (fun x => fderiv ℝ (planeWave K) x (EuclideanSpace.single i 1)) 2
      (volume.restrict (Ω : Set Point)) := by
  simp_rw [fderiv_planeWave_coordinate]
  exact (memLp_planeWave hb K).const_smul (Complex.I * (K i : ℂ))

/-- The restriction of a plane wave to a bounded open set as an `H¹` function. -/
def planeWaveH1 {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point)) (K : Point) : H1 Ω :=
  H1.ofSmooth (contDiff_planeWave K) (memLp_planeWave hb K) (memLp_partial_planeWave hb K)

theorem value_planeWaveH1_ae {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point)) (K : Point) :
    H1.value Ω (planeWaveH1 hb K) =ᵐ[volume.restrict (Ω : Set Point)] planeWave K :=
  (memLp_planeWave hb K).coeFn_toLp

theorem gradient_planeWaveH1 {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    (K : Point) (i : Fin 2) : H1.gradient Ω (planeWaveH1 hb K) i =
      (Complex.I * (K i : ℂ)) • H1.value Ω (planeWaveH1 hb K) := by
  apply Lp.ext
  have hgrad : (H1.gradient Ω (planeWaveH1 hb K) i : Point → ℂ)
      =ᵐ[volume.restrict (Ω : Set Point)] fun x => fderiv ℝ (planeWave K) x (EuclideanSpace.single i 1) :=
    (memLp_partial_planeWave hb K i).coeFn_toLp
  filter_upwards [hgrad, value_planeWaveH1_ae hb K,
    Lp.coeFn_smul (Complex.I * (K i : ℂ)) (H1.value Ω (planeWaveH1 hb K))] with x hg hv hc
  rw [hg, hc, Pi.smul_apply, hv, fderiv_planeWave_coordinate, smul_eq_mul]

theorem mass_planeWaveH1 {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point)) (K L : Point) :
    mass Ω (planeWaveH1 hb K) (planeWaveH1 hb L) =
      ∫ x in (Ω : Set Point), star (planeWave K x) * planeWave L x := by
  rw [mass_apply, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [value_planeWaveH1_ae hb K, value_planeWaveH1_ae hb L] with x hx hy
  simp only [RCLike.inner_apply, hx, hy, Complex.star_def, mul_comm]

theorem mass_planeWaveH1_self {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point)) (K : Point) :
    mass Ω (planeWaveH1 hb K) (planeWaveH1 hb K) = (((volume : Measure Point).real (Ω : Set Point)) : ℂ) := by
  have h : (fun x => star (planeWave K x) * planeWave K x) = fun _ => (1 : ℂ) := by
    funext x
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_planeWave]
    simp
  rw [mass_planeWaveH1, h, integral_const, measureReal_restrict_apply_univ, Complex.real_smul, mul_one]

theorem continuous_mass_planeWaveH1 {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    (K : Point) : Continuous (fun L => mass Ω (planeWaveH1 hb K) (planeWaveH1 hb L)) := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set Point)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  simp_rw [mass_planeWaveH1]
  refine continuous_of_dominated (bound := fun _ => 1) ?_ ?_ (integrable_const 1) ?_
  · intro L
    have hcont := (continuous_star.comp (contDiff_planeWave K).continuous).mul (contDiff_planeWave L).continuous
    exact hcont.aestronglyMeasurable
  · intro L
    exact Eventually.of_forall fun x => by simp [norm_planeWave]
  · refine Eventually.of_forall fun x => continuous_const.mul ?_
    have h : (fun L => planeWave L x) = planeWave x := by
      funext L
      rw [planeWave, planeWave, real_inner_comm L x]
    rw [h]
    exact (contDiff_planeWave x).continuous

private theorem planeWaveCoefficient_mul (x y : ℝ) :
    (starRingEnd ℂ) (Complex.I * (x : ℂ)) * (Complex.I * (y : ℂ)) = ((x * y : ℝ) : ℂ) := by
  calc
    _ = (-Complex.I * Complex.I) * ((x : ℂ) * (y : ℂ)) := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    _ = _ := by rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul, Complex.ofReal_mul]

set_option maxHeartbeats 500000 in
theorem energy_planeWaveH1 {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point)) (K L : Point) :
    energy Ω (planeWaveH1 hb K) (planeWaveH1 hb L) =
      (⟪K, L⟫_ℝ : ℂ) * mass Ω (planeWaveH1 hb K) (planeWaveH1 hb L) := by
  have hKL : ⟪K, L⟫_ℝ = ∑ i : Fin 2, K i * L i := by
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  rw [energy_apply, PiLp.inner_apply, hKL, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [gradient_planeWaveH1, gradient_planeWaveH1, inner_smul_left, inner_smul_right, mass_apply]
  rw [← mul_assoc, planeWaveCoefficient_mul]

set_option maxHeartbeats 500000 in
/-- The Helmholtz form evaluated on two plane waves. -/
theorem helmholtzForm_planeWaveH1 {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point)) (s : ℝ)
    (K L : Point) : helmholtzForm Ω s (planeWaveH1 hb K) (planeWaveH1 hb L) =
      ((⟪K, L⟫_ℝ - s : ℝ) : ℂ) * mass Ω (planeWaveH1 hb K) (planeWaveH1 hb L) := by
  change energy Ω (planeWaveH1 hb K) (planeWaveH1 hb L) -
    (s : ℂ) * mass Ω (planeWaveH1 hb K) (planeWaveH1 hb L) = _
  rw [energy_planeWaveH1, Complex.ofReal_sub, sub_mul]

set_option maxHeartbeats 750000 in
/-- The weak Laplacian on a plane wave is multiplication by the squared frequency. -/
theorem energy_dirichlet_planeWaveH1 {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    (K : Point) {v : H1 Ω} (hv : v ∈ H10 Ω) :
    energy Ω v (planeWaveH1 hb K) = ((‖K‖ ^ 2 : ℝ) : ℂ) * mass Ω v (planeWaveH1 hb K) := by
  let e := planeWaveH1 hb K
  have hp (i : Fin 2) : ⟪H1.gradient Ω v i, H1.gradient Ω e i⟫_ℂ =
      (((K i) ^ 2 : ℝ) : ℂ) * mass Ω v e := by
    let c : ℂ := Complex.I * (K i : ℂ)
    have hc : -(c ^ 2) = (((K i) ^ 2 : ℝ) : ℂ) := by
      rw [show c ^ 2 = Complex.I ^ 2 * ((K i : ℂ) ^ 2) from mul_pow ..,
        pow_two Complex.I, Complex.I_mul_I, neg_mul, neg_neg, one_mul, Complex.ofReal_pow]
    have hgrad : H1.gradient Ω e i = c • H1.value Ω e := gradient_planeWaveH1 hb K i
    calc
      _ = c * ⟪H1.gradient Ω v i, H1.value Ω e⟫_ℂ := by rw [hgrad, inner_smul_right]
      _ = c * (- (c * mass Ω v e)) := by
        rw [weak_gradient_pairing_H10 hv e i, hgrad, inner_smul_right, mass_apply]
      _ = _ := by rw [← hc]; ring
  change energy Ω v e = _
  rw [energy_apply, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => hp i

set_option maxHeartbeats 500000 in
theorem helmholtzForm_dirichlet_planeWaveH1 {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    (s : ℝ) (K : Point) {v : H1 Ω} (hv : v ∈ H10 Ω) :
    helmholtzForm Ω s v (planeWaveH1 hb K) = ((‖K‖ ^ 2 - s : ℝ) : ℂ) * mass Ω v (planeWaveH1 hb K) := by
  change energy Ω v (planeWaveH1 hb K) - (s : ℂ) * mass Ω v (planeWaveH1 hb K) = _
  rw [energy_dirichlet_planeWaveH1 hb K hv, Complex.ofReal_sub, sub_mul]

/-- A plane wave on the frequency sphere is a weak Helmholtz solution. -/
theorem planeWaveH1_mem_helmholtzSolutions {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    (s : ℝ) (K : Point) (hK : ‖K‖ ^ 2 = s) : planeWaveH1 hb K ∈ helmholtzSolutions Ω s := by
  intro v hv
  rw [helmholtzForm_dirichlet_planeWaveH1 hb s K hv, hK, sub_self, Complex.ofReal_zero, zero_mul]

end PlanarEigenvalueComparison
