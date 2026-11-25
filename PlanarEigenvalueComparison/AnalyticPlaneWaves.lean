module

public import PlanarEigenvalueComparison.PlaneWaves
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Analytic dependence of a plane wave in the form-domain norm -/

public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

private def clippedCoordinate (R : ℝ) (hR : 0 ≤ R) (i : Fin 2) : BoundedContinuousFunction Point ℂ := by
  let f (x : Point) := max (-R) (min R (x i))
  have hf : Continuous f := continuous_const.max (continuous_const.min (PiLp.continuous_apply 2 _ i))
  refine BoundedContinuousFunction.mkOfBound ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp hf⟩ (2 * R) ?_
  intro x y
  change dist (f x : ℂ) (f y : ℂ) ≤ 2 * R
  have h (z : Point) : -R ≤ f z ∧ f z ≤ R :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [(h x).1, (h x).2, (h y).1, (h y).2]

private theorem clippedCoordinate_apply (R : ℝ) (hR : 0 ≤ R) (x : Point) (hx : ‖x‖ ≤ R) (i : Fin 2) :
    clippedCoordinate R hR i x = (x i : ℂ) := by
  have hi : |x i| ≤ R := by
    have hn : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    exact hn.trans hx
  change Complex.ofReal (max (-R) (min R (x i))) = Complex.ofReal (x i)
  rw [min_eq_right (abs_le.mp hi).2, max_eq_right (abs_le.mp hi).1]

private def boundedPhase (R : ℝ) (hR : 0 ≤ R) : Point →L[ℝ] BoundedContinuousFunction Point ℂ :=
  ∑ i : Fin 2, (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i).smulRight (Complex.I • clippedCoordinate R hR i)

private theorem boundedPhase_apply (R : ℝ) (hR : 0 ≤ R) (K x : Point) (hx : ‖x‖ ≤ R) :
    boundedPhase R hR K x = Complex.I * (⟪K, x⟫_ℝ : ℂ) := by
  rw [boundedPhase, Fin.sum_univ_two, ContinuousLinearMap.add_apply]
  change (K 0 : ℝ) • (Complex.I * clippedCoordinate R hR 0 x) +
    (K 1 : ℝ) • (Complex.I * clippedCoordinate R hR 1 x) = _
  rw [clippedCoordinate_apply R hR x hx, clippedCoordinate_apply R hR x hx]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.real_smul]
  ring

private theorem boundedExp_apply (f : BoundedContinuousFunction Point ℂ) (x : Point) :
    (NormedSpace.exp f : BoundedContinuousFunction Point ℂ) x = Complex.exp (f x) := by
  let ev : BoundedContinuousFunction Point ℂ →+* ℂ :=
    { toFun := fun g => g x, map_zero' := rfl, map_one' := rfl, map_add' := fun _ _ => rfl,
      map_mul' := fun _ _ => rfl }
  have he : Continuous ev := (BoundedContinuousFunction.evalCLM ℂ x).continuous
  exact (NormedSpace.map_exp ev he f).trans (congrFun Complex.exp_eq_exp_ℂ (f x)).symm

/-- A bounded continuous extension whose restriction to the closed ball is the plane wave. -/
def boundedPlaneWave (R : ℝ) (hR : 0 ≤ R) (K : Point) : BoundedContinuousFunction Point ℂ :=
  NormedSpace.exp (boundedPhase R hR K)

theorem boundedPlaneWave_apply (R : ℝ) (hR : 0 ≤ R) (K x : Point) (hx : ‖x‖ ≤ R) :
    boundedPlaneWave R hR K x = planeWave K x := by
  rw [boundedPlaneWave, boundedExp_apply, boundedPhase_apply R hR K x hx]
  rfl

theorem analyticAt_boundedPlaneWave (R : ℝ) (hR : 0 ≤ R) (K : Point) :
    AnalyticAt ℝ (boundedPlaneWave R hR) K :=
  (NormedSpace.exp_analytic (𝕂 := ℝ) (boundedPhase R hR K)).comp ((boundedPhase R hR).analyticAt K)

set_option maxHeartbeats 1750000 in
/-- Boundedness gives a power series for the plane wave in the `L²` norm. -/
theorem analyticAt_value_planeWaveH1 (hb : Bornology.IsBounded (Ω : Set Point)) (K : Point) :
    AnalyticAt ℝ (fun L => H1.value Ω (planeWaveH1 hb L)) K := by
  obtain ⟨R, hR, hsub⟩ := hb.subset_closedBall_lt 0 (0 : Point)
  let ν := volume.restrict (Ω : Set Point)
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let J := BoundedContinuousFunction.toLp (E := ℂ) 2 ν ℝ
  let B := boundedPlaneWave R hR.le
  have he : (fun L => J (B L)) = fun L => H1.value Ω (planeWaveH1 hb L) := by
    funext L
    apply Lp.ext
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 ν ℝ (B L), value_planeWaveH1_ae hb L,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hu hxΩ
    rw [show J (B L) x = B L x from hx, hu]
    exact boundedPlaneWave_apply R hR.le L x (by simpa only [mem_closedBall, dist_zero_right] using hsub hxΩ)
  have hB : AnalyticAt ℝ B K := analyticAt_boundedPlaneWave R hR.le K
  rw [← he]
  exact (J.analyticAt (B K)).comp hB

set_option maxHeartbeats 1750000 in
/-- The plane-wave parameter is analytic in the full weak Sobolev norm. -/
theorem analyticAt_planeWaveH1 (hb : Bornology.IsBounded (Ω : Set Point)) (K : Point) :
    AnalyticAt ℝ (planeWaveH1 hb) K := by
  let a (L : Point) := H1.value Ω (planeWaveH1 hb L)
  let b (L : Point) (i : Fin 2) := (Complex.I * (L i : ℂ)) • a L
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => L2 Ω)).symm.toContinuousLinearMap
  let D := (WithLp.prodContinuousLinearEquiv 2 ℝ (L2 Ω) (GradientL2 Ω)).symm.toContinuousLinearMap
  let P := ((H1 Ω).orthogonalProjectionOnto).restrictScalars ℝ
  have ha : AnalyticAt ℝ a K := analyticAt_value_planeWaveH1 hb K
  have hB : AnalyticAt ℝ b K := analyticAt_pi_iff.mpr fun i => by
    let p : Point →L[ℝ] ℝ := PiLp.proj 2 _ i
    have hp : AnalyticAt ℝ (fun L => (L i : ℂ)) K := (Complex.ofRealCLM.comp p).analyticAt K
    exact (analyticAt_const.mul hp).smul ha
  have hb' : AnalyticAt ℝ (fun L => T (b L)) K := (T.analyticAt _).comp hB
  have hD : AnalyticAt ℝ (fun L => D (a L, T (b L))) K := (D.analyticAt _).comp (ha.prod hb')
  have he (L : Point) : D (a L, T (b L)) = (planeWaveH1 hb L : SobolevAmbient Ω) := by
    apply WithLp.ofLp_injective 2
    change (a L, T (b L)) = (H1.value Ω (planeWaveH1 hb L), H1.gradient Ω (planeWaveH1 hb L))
    refine Prod.ext ?_ ?_
    · rfl
    · apply PiLp.ext
      intro i
      exact (gradient_planeWaveH1 hb L i).symm
  have he' : (fun L => P (D (a L, T (b L)))) = planeWaveH1 hb := by
    funext L
    rw [he]
    exact (H1 Ω).orthogonalProjectionOnto_mem_subspace_eq_self (planeWaveH1 hb L)
  rw [← he']
  exact (P.analyticAt _).comp hD

end PlanarEigenvalueComparison
