module

public import PlanarEigenvalueComparison.BoundedMultiplier
public import PlanarEigenvalueComparison.WeakTests
import Mathlib.Tactic.LinearCombination

/-! # Multiplication of a Sobolev function by a smooth real coefficient -/

public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

/-- A uniform bound for a real coefficient on the domain. -/
def RealCoefficientBound (Ω : Opens Point) (f : Point → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ (Ω : Set Point), ‖(f x : ℂ)‖ ≤ C

theorem realCoefficientBound_of_bounded (hb : Bornology.IsBounded (Ω : Set Point))
    {f : Point → ℝ} (hf : Continuous f) : RealCoefficientBound Ω f := by
  obtain ⟨c, hc⟩ := hb.isCompact_closure.exists_bound_of_continuousOn
    (Complex.continuous_ofReal.comp hf).continuousOn
  exact ⟨max c 0, le_max_right _ _, fun x hx => (hc x (subset_closure hx)).trans (le_max_left _ _)⟩

theorem realCoefficientBound_of_compactSupport {f : Point → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) : RealCoefficientBound Ω f := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (Complex.continuous_ofReal.comp hf).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x _ => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, norm_zero]
    exact le_max_right _ _

/-- Pointwise multiplication by a bounded continuous real coefficient. -/
def mulRealL2 {f : Point → ℝ} (hf : Continuous f) (hb : RealCoefficientBound Ω f) : L2 Ω →L[ℂ] L2 Ω :=
  let h := Classical.choose_spec hb
  mulL2 (Complex.continuous_ofReal.comp hf).aestronglyMeasurable h.1
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono h.2)

theorem mulRealL2_ae {f : Point → ℝ} (hf : Continuous f) (hb : RealCoefficientBound Ω f) (u : L2 Ω) :
    mulRealL2 hf hb u =ᵐ[volume.restrict (Ω : Set Point)] fun x => (f x : ℂ) * u x := by
  unfold mulRealL2
  exact mulL2_ae _ _ _ u

theorem inner_mulRealL2_left {f : Point → ℝ}
    (hf : Continuous f) (hb : RealCoefficientBound Ω f) (u v : L2 Ω) :
    ⟪mulRealL2 hf hb u, v⟫_ℂ = ⟪u, mulRealL2 hf hb v⟫_ℂ := by
  unfold mulRealL2
  exact inner_mulL2_left_of_real _ _ _ (fun x => Complex.conj_ofReal (f x)) u v

def partialCoefficient (f : Point → ℝ) (i : Fin 2) (x : Point) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

private theorem contDiff_partialCoefficient {f : Point → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (partialCoefficient f i) :=
  (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

/-- The value and first partial derivatives of a multiplier are bounded. -/
structure RealSobolevCoefficientBound (Ω : Opens Point) (f : Point → ℝ) : Prop where
  value : RealCoefficientBound Ω f
  derivative : ∀ i, RealCoefficientBound Ω (partialCoefficient f i)

theorem realSobolevCoefficientBound_of_bounded (hb : Bornology.IsBounded (Ω : Set Point))
    {f : Point → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : RealSobolevCoefficientBound Ω f :=
  ⟨realCoefficientBound_of_bounded hb hf.continuous,
    fun i => realCoefficientBound_of_bounded hb (contDiff_partialCoefficient hf i).continuous⟩

theorem realSobolevCoefficientBound_of_compactSupport {f : Point → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) : RealSobolevCoefficientBound Ω f := by
  refine ⟨realCoefficientBound_of_compactSupport hf.continuous hc, fun i => ?_⟩
  apply realCoefficientBound_of_compactSupport (contDiff_partialCoefficient hf i).continuous
  apply hc.mono'
  intro x hx
  by_contra h
  exact hx (by rw [partialCoefficient, fderiv_of_notMem_tsupport ℝ h, zero_apply])

private def mulRealTest {f : Point → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) :=
  ⟨fun x => f x * φ x, hf.mul φ.contDiff, φ.hasCompactSupport.mul_left,
    (tsupport_mul_subset_right (f := f) (g := (φ : Point → ℝ))).trans φ.tsupport_subset⟩

private theorem testPartial_mulRealTest {f : Point → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (φ : 𝓓(Ω, ℝ)) (i : Fin 2) :
    testPartial i (mulRealTest hf φ) = mulRealTest hf (testPartial i φ) +
      mulRealTest (contDiff_partialCoefficient hf i) φ := by
  ext x
  rw [testPartial_apply]
  change fderiv ℝ (f * (φ : Point → ℝ)) x (EuclideanSpace.single i 1) =
    f x * testPartial i φ x + partialCoefficient f i x * φ x
  rw [fderiv_mul ((hf.differentiable (by simp)) x)
    ((φ.contDiff.differentiable (by simp)) x), testPartial_apply]
  simp [partialCoefficient, smul_eq_mul, mul_comm, add_comm]

private theorem realTestValue_add (φ ψ : 𝓓(Ω, ℝ)) :
    realTestValue (φ + ψ) = realTestValue φ + realTestValue ψ := by
  apply Lp.ext
  filter_upwards [(realTest_memLp (φ + ψ)).coeFn_toLp, (realTest_memLp φ).coeFn_toLp,
    (realTest_memLp ψ).coeFn_toLp, Lp.coeFn_add (realTestValue φ) (realTestValue ψ)] with x hsum hφ hψ hadd
  change (realTest_memLp (φ + ψ)).toLp _ x = (realTestValue φ + realTestValue ψ) x
  rw [hsum, hadd, Pi.add_apply]
  change (((φ + ψ) x : ℝ) : ℂ) = (realTest_memLp φ).toLp _ x + (realTest_memLp ψ).toLp _ x
  rw [hφ, hψ]
  simp

private theorem realTestValue_mulRealTest {f : Point → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hb : RealCoefficientBound Ω f) (φ : 𝓓(Ω, ℝ)) :
    realTestValue (mulRealTest hf φ) = mulRealL2 hf.continuous hb (realTestValue φ) := by
  apply Lp.ext
  filter_upwards [(realTest_memLp (mulRealTest hf φ)).coeFn_toLp, (realTest_memLp φ).coeFn_toLp,
    mulRealL2_ae hf.continuous hb (realTestValue φ)] with x hm hf' hmul
  change (realTest_memLp (mulRealTest hf φ)).toLp _ x = mulRealL2 hf.continuous hb (realTestValue φ) x
  rw [hm, hmul]
  change ((f x * φ x : ℝ) : ℂ) = (f x : ℂ) * (realTest_memLp φ).toLp _ x
  rw [hf', Complex.ofReal_mul]

set_option maxHeartbeats 1500000 in
private theorem isWeakGradient_mulReal {f : Point → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hb : RealSobolevCoefficientBound Ω f) (u : H1 Ω) :
    IsWeakGradient (mulRealL2 hf.continuous hb.value (H1.value Ω u))
      (WithLp.toLp 2 fun i => mulRealL2 hf.continuous hb.value (H1.gradient Ω u i) +
        mulRealL2 (contDiff_partialCoefficient hf i).continuous (hb.derivative i) (H1.value Ω u)) := by
  intro i φ
  have h := u.property i (mulRealTest hf φ)
  rw [testPartial_mulRealTest, realTestValue_add, realTestValue_mulRealTest hf hb.value,
    realTestValue_mulRealTest (contDiff_partialCoefficient hf i) (hb.derivative i),
    realTestValue_mulRealTest hf hb.value, inner_add_left,
    inner_mulRealL2_left, inner_mulRealL2_left, inner_mulRealL2_left] at h
  change ⟪realTestValue (testPartial i φ), mulRealL2 hf.continuous hb.value (H1.value Ω u)⟫_ℂ =
    -⟪realTestValue φ, mulRealL2 hf.continuous hb.value (H1.gradient Ω u i) +
      mulRealL2 (contDiff_partialCoefficient hf i).continuous (hb.derivative i) (H1.value Ω u)⟫_ℂ
  change ⟪realTestValue (testPartial i φ), mulRealL2 hf.continuous hb.value (H1.value Ω u)⟫_ℂ +
    ⟪realTestValue φ, mulRealL2 (contDiff_partialCoefficient hf i).continuous (hb.derivative i) (H1.value Ω u)⟫_ℂ =
      -⟪realTestValue φ, mulRealL2 hf.continuous hb.value (H1.gradient Ω u i)⟫_ℂ at h
  rw [inner_add_right]
  linear_combination h

private def mulRealJet {f : Point → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hb : RealSobolevCoefficientBound Ω f) : H1 Ω →L[ℂ] SobolevAmbient Ω :=
  let a := (mulRealL2 hf.continuous hb.value).comp (H1.value Ω)
  let g := ContinuousLinearMap.pi fun i : Fin 2 =>
    (mulRealL2 hf.continuous hb.value).comp ((PiLp.proj 2 (fun _ : Fin 2 => L2 Ω) i).comp (H1.gradient Ω)) +
      (mulRealL2 (contDiff_partialCoefficient hf i).continuous (hb.derivative i)).comp (H1.value Ω)
  let b := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => L2 Ω)).symm.toContinuousLinearMap.comp g
  (WithLp.prodContinuousLinearEquiv 2 ℂ (L2 Ω) (GradientL2 Ω)).symm.toContinuousLinearMap.comp (a.prod b)

/-- Pointwise multiplication of a Sobolev function by a smooth real coefficient. -/
def mulRealH1 {f : Point → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hb : RealSobolevCoefficientBound Ω f) :
    H1 Ω →L[ℂ] H1 Ω := (mulRealJet hf hb).codRestrict (H1 Ω) (isWeakGradient_mulReal hf hb)

theorem value_mulRealH1 {f : Point → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hb : RealSobolevCoefficientBound Ω f) (u : H1 Ω) :
    H1.value Ω (mulRealH1 hf hb u) =ᵐ[volume.restrict (Ω : Set Point)]
      fun x => (f x : ℂ) * H1.value Ω u x := mulRealL2_ae hf.continuous hb.value (H1.value Ω u)

theorem gradient_mulRealH1 {f : Point → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hb : RealSobolevCoefficientBound Ω f) (u : H1 Ω) (i : Fin 2) :
    H1.gradient Ω (mulRealH1 hf hb u) i =ᵐ[volume.restrict (Ω : Set Point)]
      fun x => (f x : ℂ) * H1.gradient Ω u i x +
        (fderiv ℝ f x (EuclideanSpace.single i 1) : ℂ) * H1.value Ω u x := by
  let a := mulRealL2 hf.continuous hb.value (H1.gradient Ω u i)
  let b := mulRealL2 (contDiff_partialCoefficient hf i).continuous (hb.derivative i) (H1.value Ω u)
  change a + b =ᵐ[volume.restrict (Ω : Set Point)] _
  filter_upwards [Lp.coeFn_add a b, mulRealL2_ae hf.continuous hb.value (H1.gradient Ω u i),
    mulRealL2_ae (contDiff_partialCoefficient hf i).continuous (hb.derivative i) (H1.value Ω u)] with x hx ha hb'
  rw [hx, Pi.add_apply, show a x = _ from ha, show b x = _ from hb']
  rfl

private def mulRealComplexTest {f : Point → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (φ : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ) :=
  ⟨fun x => (f x : ℂ) * φ x, (Complex.ofRealCLM.contDiff.comp hf).mul φ.contDiff, φ.hasCompactSupport.mul_left,
    (tsupport_mul_subset_right (f := fun x => (f x : ℂ)) (g := (φ : Point → ℂ))).trans φ.tsupport_subset⟩

private theorem mulRealH1_ofTest {f : Point → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hb : RealSobolevCoefficientBound Ω f) (φ : 𝓓(Ω, ℂ)) :
    mulRealH1 hf hb (H1.ofTest φ) = H1.ofTest (mulRealComplexTest hf φ) := by
  apply H1.value_injective Ω
  apply Lp.ext
  filter_upwards [value_mulRealH1 hf hb (H1.ofTest φ), (test_memLp φ).coeFn_toLp,
    (test_memLp (mulRealComplexTest hf φ)).coeFn_toLp] with x hx hφ hmul
  rw [hx, H1.value_ofTest, hφ]
  exact hmul.symm

theorem mulRealH1_mem_H10 {f : Point → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hb : RealSobolevCoefficientBound Ω f) {u : H1 Ω} (hu : u ∈ H10 Ω) :
    mulRealH1 hf hb u ∈ H10 Ω := by
  let T := (mulRealH1 hf hb).toLinearMap
  let S := (H10 Ω).comap T
  have hS : IsClosed (S : Set (H1 Ω)) := (Submodule.isClosed_topologicalClosure _).preimage (mulRealH1 hf hb).continuous
  have hT : Submodule.span ℂ (range (H1.ofTest (Ω := Ω))) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨φ, rfl⟩
    change mulRealH1 hf hb (H1.ofTest φ) ∈ H10 Ω
    rw [mulRealH1_ofTest]
    exact H1.ofTest_mem_H10 _
  exact closure_minimal hT hS hu

end PlanarEigenvalueComparison
