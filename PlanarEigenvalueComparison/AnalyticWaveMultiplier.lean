module

public import PlanarEigenvalueComparison.AnalyticPlaneWaves
public import PlanarEigenvalueComparison.PlaneWaveMultiplier
public import PlanarEigenvalueComparison.AnalyticForms
import Mathlib.Tactic.Ring

/-! # Analytic dependence of the modulation of Sobolev families -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Filter MeasureTheory Metric TopologicalSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

private def boundedFunctionMulL2 (Ω : Opens Point) (f : BoundedContinuousFunction Point ℂ) : L2 Ω →L[ℂ] L2 Ω :=
  mulL2 f.continuous.aestronglyMeasurable (norm_nonneg f)
    (Eventually.of_forall f.norm_coe_le_norm)

private theorem boundedFunctionMulL2_ae (f : BoundedContinuousFunction Point ℂ) (u : L2 Ω) :
    boundedFunctionMulL2 Ω f u =ᵐ[volume.restrict (Ω : Set Point)] fun x => f x * u x := mulL2_ae _ _ _ u

private def boundedFunctionMulL2Linear (Ω : Opens Point) : BoundedContinuousFunction Point ℂ →ₗ[ℂ] L2 Ω →L[ℂ] L2 Ω where
  toFun := boundedFunctionMulL2 Ω
  map_add' f g := by
    ext u : 1
    apply Lp.ext
    filter_upwards [boundedFunctionMulL2_ae (f + g) u, boundedFunctionMulL2_ae f u, boundedFunctionMulL2_ae g u,
      Lp.coeFn_add (boundedFunctionMulL2 Ω f u) (boundedFunctionMulL2 Ω g u)] with x hx hf hg hs
    change boundedFunctionMulL2 Ω (f + g) u x = (boundedFunctionMulL2 Ω f u + boundedFunctionMulL2 Ω g u) x
    rw [hx, hs, Pi.add_apply, hf, hg]
    change (f x + g x) * u x = _
    exact add_mul _ _ _
  map_smul' c f := by
    ext u : 1
    apply Lp.ext
    filter_upwards [boundedFunctionMulL2_ae (c • f) u, boundedFunctionMulL2_ae f u,
      Lp.coeFn_smul c (boundedFunctionMulL2 Ω f u)] with x hx hf hs
    change boundedFunctionMulL2 Ω (c • f) u x = (c • boundedFunctionMulL2 Ω f u) x
    rw [hx, hs, Pi.smul_apply, hf]
    change (c * f x) * u x = c * (f x * u x)
    exact mul_assoc _ _ _

private def boundedFunctionMulL2CLM (Ω : Opens Point) :
    BoundedContinuousFunction Point ℂ →L[ℂ] L2 Ω →L[ℂ] L2 Ω :=
  (boundedFunctionMulL2Linear Ω).mkContinuous 1 fun f => by
    change ‖boundedFunctionMulL2 Ω f‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact norm_mulL2_le _ _ _

set_option maxHeartbeats 1550000 in
theorem analyticAt_mulPlaneWaveL2 (hb : Bornology.IsBounded (Ω : Set Point)) (K : Point) :
    AnalyticAt ℝ (mulPlaneWaveL2 Ω) K := by
  obtain ⟨R, hR, hsub⟩ := hb.subset_closedBall_lt 0 (0 : Point)
  let T := (boundedFunctionMulL2CLM Ω).restrictScalars ℝ
  let F := boundedPlaneWave R hR.le
  have hF : AnalyticAt ℝ F K := analyticAt_boundedPlaneWave R hR.le K
  have hf : (fun L => T (F L)) = mulPlaneWaveL2 Ω := by
    funext L
    ext u : 1
    apply Lp.ext
    filter_upwards [boundedFunctionMulL2_ae (F L) u, mulPlaneWaveL2_ae L u,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hy hz
    change boundedFunctionMulL2 Ω (F L) u x = mulPlaneWaveL2 Ω L u x
    rw [hx, hy, show F L x = planeWave L x from boundedPlaneWave_apply R hR.le L x
      (by simpa only [mem_closedBall, dist_zero_right] using hsub hz)]
  rw [← hf]
  exact (T.analyticAt _).comp hF

set_option maxHeartbeats 2950000 in
theorem analyticAt_mulPlaneWaveH1_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hb : Bornology.IsBounded (Ω : Set Point)) {K : X → Point} {u : X → H1 Ω} {x : X}
    (hK : AnalyticAt ℝ K x) (hu : AnalyticAt ℝ u x) : AnalyticAt ℝ (fun y => mulPlaneWaveH1 hb (K y) (u y)) x := by
  let e (y : X) := mulPlaneWaveH1 hb (K y) (u y)
  let a (y : X) := mulPlaneWaveL2 Ω (K y) (H1.value Ω (u y))
  let b (y : X) (i : Fin 2) := mulPlaneWaveL2 Ω (K y) (H1.gradient Ω (u y) i) +
    (Complex.I * (K y i : ℂ)) • a y
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => L2 Ω)).symm.toContinuousLinearMap
  let D := (WithLp.prodContinuousLinearEquiv 2 ℝ (L2 Ω) (GradientL2 Ω)).symm.toContinuousLinearMap
  let P := ((H1 Ω).orthogonalProjectionOnto).restrictScalars ℝ
  have hL := (analyticAt_mulPlaneWaveL2 hb (K x)).comp hK
  have ha : AnalyticAt ℝ a x := analyticAt_clmApply_complex hL ((((H1.value Ω).restrictScalars ℝ).analyticAt _).comp hu)
  have hb' : AnalyticAt ℝ b x := analyticAt_pi_iff.mpr fun i => by
    let p : Point →L[ℝ] ℝ := PiLp.proj 2 _ i
    let q := ((PiLp.proj 2 (fun _ : Fin 2 => L2 Ω) i).comp (H1.gradient Ω)).restrictScalars ℝ
    have hp : AnalyticAt ℝ (fun y => (K y i : ℂ)) x := ((Complex.ofRealCLM.comp p).analyticAt _).comp hK
    exact (analyticAt_clmApply_complex hL ((q.analyticAt _).comp hu)).add ((analyticAt_const.mul hp).smul ha)
  have hD : AnalyticAt ℝ (fun y => D (a y, T (b y))) x :=
    (D.analyticAt _).comp (ha.prod ((T.analyticAt _).comp hb'))
  have he (y : X) : D (a y, T (b y)) = (e y : SobolevAmbient Ω) := by
    apply WithLp.ofLp_injective 2
    change (a y, T (b y)) = (H1.value Ω (e y), H1.gradient Ω (e y))
    refine Prod.ext (value_mulPlaneWaveH1 hb (K y) (u y)).symm ?_
    apply PiLp.ext
    intro i
    change b y i = H1.gradient Ω (e y) i
    exact ((gradient_mulPlaneWaveH1 hb (K y) (u y) i).trans (by rw [value_mulPlaneWaveH1])).symm
  have hE : (fun y => P (D (a y, T (b y)))) = e := by
    funext y
    rw [he]
    exact (H1 Ω).orthogonalProjectionOnto_mem_subspace_eq_self (e y)
  change AnalyticAt ℝ e x
  rw [← hE]
  exact (P.analyticAt _).comp hD

end PlanarEigenvalueComparison
