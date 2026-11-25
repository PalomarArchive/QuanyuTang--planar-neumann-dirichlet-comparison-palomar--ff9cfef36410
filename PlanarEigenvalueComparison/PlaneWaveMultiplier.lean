module

public import PlanarEigenvalueComparison.SobolevMultiplier
public import PlanarEigenvalueComparison.PlaneWaves
import Mathlib.Tactic.Ring

/-! # Sobolev multiplication by a plane wave and the weak product rule -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

private theorem planeWave_re_smooth (K : Point) : ContDiff ℝ (⊤ : ℕ∞) (fun x => (planeWave K x).re) :=
  Complex.reCLM.contDiff.comp (contDiff_planeWave K)

private theorem planeWave_im_smooth (K : Point) : ContDiff ℝ (⊤ : ℕ∞) (fun x => (planeWave K x).im) :=
  Complex.imCLM.contDiff.comp (contDiff_planeWave K)

/-- Multiplication by the wave on `L²`, including its zero extension representative. -/
def mulPlaneWaveL2 (Ω : Opens Point) (K : Point) : L2 Ω →L[ℂ] L2 Ω :=
  mulL2 (contDiff_planeWave K).continuous.aestronglyMeasurable zero_le_one
    (Eventually.of_forall fun x => (norm_planeWave K x).le)

theorem mulPlaneWaveL2_ae (K : Point) (u : L2 Ω) :
    mulPlaneWaveL2 Ω K u =ᵐ[volume.restrict (Ω : Set Point)] fun x => planeWave K x * u x :=
  mulL2_ae _ _ _ u

theorem planeWave_neg_eq_conj (K x : Point) : planeWave (-K) x = (starRingEnd ℂ) (planeWave K x) := by
  unfold planeWave
  rw [← Complex.exp_conj, inner_neg_left, Complex.ofReal_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
    mul_neg, neg_mul]

theorem planeWave_mul_neg (K x : Point) : planeWave K x * planeWave (-K) x = 1 := by
  rw [planeWave, planeWave, ← Complex.exp_add, inner_neg_left, Complex.ofReal_neg, mul_neg, add_neg_cancel,
    Complex.exp_zero]

theorem mulPlaneWaveL2_cancel (K : Point) (u : L2 Ω) :
    mulPlaneWaveL2 Ω K (mulPlaneWaveL2 Ω (-K) u) = u := by
  apply Lp.ext
  filter_upwards [mulPlaneWaveL2_ae K (mulPlaneWaveL2 Ω (-K) u), mulPlaneWaveL2_ae (-K) u] with x hx hy
  rw [hx, hy, ← mul_assoc, planeWave_mul_neg, one_mul]

theorem inner_mulPlaneWaveL2_left (K : Point) (u v : L2 Ω) :
    ⟪mulPlaneWaveL2 Ω K u, v⟫_ℂ = ⟪u, mulPlaneWaveL2 Ω (-K) v⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulPlaneWaveL2_ae K u, mulPlaneWaveL2_ae (-K) v] with x hu hv
  rw [hu, hv, planeWave_neg_eq_conj]
  simp only [RCLike.inner_apply, map_mul]
  ring

/-- Multiplication by the wave on the form domain. -/
def mulPlaneWaveH1 (hb : Bornology.IsBounded (Ω : Set Point)) (K : Point) : H1 Ω →L[ℂ] H1 Ω :=
  mulRealH1 (planeWave_re_smooth K) (realSobolevCoefficientBound_of_bounded hb (planeWave_re_smooth K)) +
    Complex.I • mulRealH1 (planeWave_im_smooth K) (realSobolevCoefficientBound_of_bounded hb (planeWave_im_smooth K))

theorem mulPlaneWaveH1_mem_H10 (hb : Bornology.IsBounded (Ω : Set Point)) (K : Point) {u : H1 Ω}
    (hu : u ∈ H10 Ω) : mulPlaneWaveH1 hb K u ∈ H10 Ω :=
  Submodule.add_mem _ (mulRealH1_mem_H10 _ _ hu) (Submodule.smul_mem _ _ (mulRealH1_mem_H10 _ _ hu))

set_option maxHeartbeats 1350000 in
theorem value_mulPlaneWaveH1 (hb : Bornology.IsBounded (Ω : Set Point)) (K : Point) (u : H1 Ω) :
    H1.value Ω (mulPlaneWaveH1 hb K u) = mulPlaneWaveL2 Ω K (H1.value Ω u) := by
  let R := mulRealH1 (planeWave_re_smooth K) (realSobolevCoefficientBound_of_bounded hb (planeWave_re_smooth K)) u
  let I := mulRealH1 (planeWave_im_smooth K) (realSobolevCoefficientBound_of_bounded hb (planeWave_im_smooth K)) u
  change H1.value Ω (R + Complex.I • I) = _
  rw [map_add, map_smul]
  apply Lp.ext
  filter_upwards [value_mulRealH1 (planeWave_re_smooth K) _ u, value_mulRealH1 (planeWave_im_smooth K) _ u,
    mulPlaneWaveL2_ae K (H1.value Ω u), Lp.coeFn_smul Complex.I (H1.value Ω I),
    Lp.coeFn_add (H1.value Ω R) (Complex.I • H1.value Ω I)] with x hr hi hp hs ha
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, show H1.value Ω R x = _ from hr, show H1.value Ω I x = _ from hi, hp]
  simp only [smul_eq_mul]
  calc
    _ = (((planeWave K x).re : ℂ) + ((planeWave K x).im : ℂ) * Complex.I) * H1.value Ω u x := by ring
    _ = _ := by rw [Complex.re_add_im]

set_option maxHeartbeats 2750000 in
theorem gradient_mulPlaneWaveH1 (hb : Bornology.IsBounded (Ω : Set Point)) (K : Point) (u : H1 Ω) (i : Fin 2) :
    H1.gradient Ω (mulPlaneWaveH1 hb K u) i = mulPlaneWaveL2 Ω K (H1.gradient Ω u i) +
      (Complex.I * (K i : ℂ)) • H1.value Ω (mulPlaneWaveH1 hb K u) := by
  let R := mulRealH1 (planeWave_re_smooth K) (realSobolevCoefficientBound_of_bounded hb (planeWave_re_smooth K)) u
  let I := mulRealH1 (planeWave_im_smooth K) (realSobolevCoefficientBound_of_bounded hb (planeWave_im_smooth K)) u
  let A := mulPlaneWaveL2 Ω K (H1.gradient Ω u i)
  let B := mulPlaneWaveL2 Ω K (H1.value Ω u)
  let c := Complex.I * (K i : ℂ)
  change H1.gradient Ω (R + Complex.I • I) i = A + c • H1.value Ω (mulPlaneWaveH1 hb K u)
  rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, value_mulPlaneWaveH1]
  apply Lp.ext
  filter_upwards [gradient_mulRealH1 (planeWave_re_smooth K) _ u i, gradient_mulRealH1 (planeWave_im_smooth K) _ u i,
    mulPlaneWaveL2_ae K (H1.gradient Ω u i), mulPlaneWaveL2_ae K (H1.value Ω u),
    Lp.coeFn_smul Complex.I (H1.gradient Ω I i), Lp.coeFn_add (H1.gradient Ω R i) (Complex.I • H1.gradient Ω I i),
    Lp.coeFn_smul c B, Lp.coeFn_add A (c • B)] with x hr hi hp hq hs ht hu hv
  rw [ht, hv, Pi.add_apply, Pi.add_apply, hs, hu, Pi.smul_apply, Pi.smul_apply,
    show H1.gradient Ω R i x = _ from hr, show H1.gradient Ω I i x = _ from hi,
    show A x = _ from hp, show B x = _ from hq]
  let b := EuclideanSpace.single i (1 : ℝ)
  have hR : fderiv ℝ (fun x => (planeWave K x).re) x b = (fderiv ℝ (planeWave K) x b).re := by
    exact congrArg (fun T : Point →L[ℝ] ℝ => T b)
      (Complex.reCLM.hasFDerivAt.comp x ((contDiff_planeWave K).differentiable (by simp) x).hasFDerivAt).fderiv
  have hI : fderiv ℝ (fun x => (planeWave K x).im) x b = (fderiv ℝ (planeWave K) x b).im := by
    exact congrArg (fun T : Point →L[ℝ] ℝ => T b)
      (Complex.imCLM.hasFDerivAt.comp x ((contDiff_planeWave K).differentiable (by simp) x).hasFDerivAt).fderiv
  rw [hR, hI]
  simp only [smul_eq_mul]
  calc
    _ = (((planeWave K x).re : ℂ) + ((planeWave K x).im : ℂ) * Complex.I) * H1.gradient Ω u i x +
          (((fderiv ℝ (planeWave K) x b).re : ℂ) + ((fderiv ℝ (planeWave K) x b).im : ℂ) * Complex.I) *
            H1.value Ω u x := by ring
    _ = _ := by
      rw [Complex.re_add_im, Complex.re_add_im, fderiv_planeWave_coordinate]
      simp only [c, mul_assoc]

end PlanarEigenvalueComparison
