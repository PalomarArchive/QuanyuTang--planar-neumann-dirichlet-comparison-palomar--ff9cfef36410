/-
The weak-gradient graph follows the real construction in the Neumann
eigenvalue product formalization of Quanyu Tang and Zuoqin Wang (Apache-2.0).
-/
module

public import PlanarEigenvalueComparison.Domain
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic

/-! # The weak Sobolev spaces on open subsets of the plane -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace

namespace PlanarEigenvalueComparison

/-- Complex square-integrable functions for Lebesgue measure restricted to `Ω`. -/
abbrev L2 (Ω : Opens Point) := Lp ℂ 2 (volume.restrict (Ω : Set Point))

/-- The Hilbert product of the two spaces of partial derivatives. -/
abbrev GradientL2 (Ω : Opens Point) := PiLp 2 (fun _ : Fin 2 => L2 Ω)

/-- The Hilbert space of candidate function-gradient pairs. -/
abbrev SobolevAmbient (Ω : Opens Point) := WithLp 2 (L2 Ω × GradientL2 Ω)

/-- A coordinate partial derivative of a smooth compactly supported test function. -/
def testPartial {Ω : Opens Point} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (φ : 𝓓(Ω, E)) : 𝓓(Ω, E) :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ

theorem testPartial_apply {Ω : Opens Point} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (φ : 𝓓(Ω, E)) (x : Point) :
    testPartial i φ x = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  rw [testPartial, TestFunction.lineDerivCLM_apply_of_le (by simp),
    (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]

theorem realTest_memLp {Ω : Opens Point} (φ : 𝓓(Ω, ℝ)) :
    MemLp (fun x => (φ x : ℂ)) 2 (volume.restrict (Ω : Set Point)) :=
  ((Complex.continuous_ofReal.comp φ.continuous).memLp_of_hasCompactSupport
    (φ.hasCompactSupport.comp_left Complex.ofReal_zero)).restrict _

/-- The class in complex `L²` represented by a real test function. -/
def realTestValue {Ω : Opens Point} (φ : 𝓓(Ω, ℝ)) : L2 Ω :=
  (realTest_memLp φ).toLp _

theorem inner_realTestValue {Ω : Opens Point} (φ : 𝓓(Ω, ℝ)) (u : L2 Ω) :
    ⟪realTestValue φ, u⟫_ℂ = ∫ x in (Ω : Set Point), φ x • u x := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(realTest_memLp φ).coeFn_toLp] with x hx
  change ⟪(realTest_memLp φ).toLp _ x, u x⟫_ℂ = φ x • u x
  rw [hx]
  simp [RCLike.inner_apply, Complex.real_smul, mul_comm]

/-- The two components of `g` are the distributional partial derivatives of `u`.
Real test functions suffice for complex distributions. -/
def IsWeakGradient {Ω : Opens Point} (u : L2 Ω) (g : GradientL2 Ω) : Prop :=
  ∀ (i : Fin 2) (φ : 𝓓(Ω, ℝ)),
    ⟪realTestValue (testPartial i φ), u⟫_ℂ = -⟪realTestValue φ, g i⟫_ℂ

theorem isWeakGradient_iff_integral {Ω : Opens Point} {u : L2 Ω} {g : GradientL2 Ω} :
    IsWeakGradient u g ↔ ∀ (i : Fin 2) (φ : 𝓓(Ω, ℝ)),
      (∫ x in (Ω : Set Point), (fderiv ℝ φ x (EuclideanSpace.single i 1)) • u x) =
        -(∫ x in (Ω : Set Point), φ x • g i x) := by
  simp only [IsWeakGradient, inner_realTestValue, testPartial_apply]

theorem eq_of_inner_realTestValue {Ω : Opens Point} {u v : L2 Ω}
    (h : ∀ φ : 𝓓(Ω, ℝ), ⟪realTestValue φ, u⟫_ℂ = ⟪realTestValue φ, v⟫_ℂ) : u = v := by
  have hloc (w : L2 Ω) : LocallyIntegrableOn (w : Point → ℂ) (Ω : Set Point) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp w).locallyIntegrable (by norm_num))
  have hdist : Distribution.ofFun Ω (u : Point → ℂ) volume ⊤ =
      Distribution.ofFun Ω (v : Point → ℂ) volume ⊤ := by
    ext φ
    rw [Distribution.ofFun_apply (hloc u), Distribution.ofFun_apply (hloc v)]
    have hrestrict (w : L2 Ω) : (∫ x, φ x • w x) = ∫ x in (Ω : Set Point), φ x • w x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [φ.zero_on_compl hx]).symm
    rw [hrestrict u, hrestrict v, ← inner_realTestValue, ← inner_realTestValue]
    exact h φ
  exact Lp.ext (Distribution.ofFun_injective (hloc u) (hloc v) hdist)

theorem IsWeakGradient.unique {Ω : Opens Point} {u : L2 Ω} {g g' : GradientL2 Ω}
    (hg : IsWeakGradient u g) (hg' : IsWeakGradient u g') : g = g' := by
  apply PiLp.ext
  intro i
  exact eq_of_inner_realTestValue fun φ => neg_injective ((hg i φ).symm.trans (hg' i φ))

/-- The Sobolev space `H¹(Ω)` as the graph of the distributional gradient. -/
def H1 (Ω : Opens Point) : Submodule ℂ (SobolevAmbient Ω) where
  carrier := {w | IsWeakGradient w.fst w.snd}
  zero_mem' := by
    change IsWeakGradient (0 : L2 Ω) (0 : GradientL2 Ω)
    simp [IsWeakGradient]
  add_mem' {u v} hu hv := by
    change IsWeakGradient u.fst u.snd at hu
    change IsWeakGradient v.fst v.snd at hv
    change IsWeakGradient (u.fst + v.fst) (u.snd + v.snd)
    intro i φ
    change ⟪realTestValue (testPartial i φ), u.fst + v.fst⟫_ℂ =
      -⟪realTestValue φ, u.snd i + v.snd i⟫_ℂ
    rw [inner_add_right, inner_add_right, hu i φ, hv i φ, neg_add]
  smul_mem' c u hu := by
    change IsWeakGradient u.fst u.snd at hu
    change IsWeakGradient (c • u.fst) (c • u.snd)
    intro i φ
    change ⟪realTestValue (testPartial i φ), c • u.fst⟫_ℂ =
      -⟪realTestValue φ, c • u.snd i⟫_ℂ
    rw [inner_smul_right, inner_smul_right, hu i φ, mul_neg]

theorem isClosed_H1 (Ω : Opens Point) : IsClosed (H1 Ω : Set (SobolevAmbient Ω)) := by
  change IsClosed {w : SobolevAmbient Ω | IsWeakGradient w.fst w.snd}
  simp only [IsWeakGradient, Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun φ => ?_
  have hgrad : Continuous (fun w : SobolevAmbient Ω => w.snd i) :=
    ((PiLp.proj 2 _ i : GradientL2 Ω →L[ℂ] L2 Ω).continuous).comp
      (WithLp.continuous_snd 2 (L2 Ω) (GradientL2 Ω))
  exact isClosed_eq (continuous_const.inner (WithLp.continuous_fst 2 (L2 Ω) (GradientL2 Ω)))
    (continuous_const.inner hgrad).neg

instance (Ω : Opens Point) : CompleteSpace (H1 Ω) :=
  (isClosed_H1 Ω).isComplete.completeSpace_coe

/-- The inclusion of `H¹(Ω)` into `L²(Ω)`. -/
def H1.value (Ω : Opens Point) : H1 Ω →L[ℂ] L2 Ω :=
  (WithLp.fstL 2 ℂ (L2 Ω) (GradientL2 Ω)).domRestrict (H1 Ω)

/-- The distributional gradient as a continuous linear map on `H¹(Ω)`. -/
def H1.gradient (Ω : Opens Point) : H1 Ω →L[ℂ] GradientL2 Ω :=
  (WithLp.sndL 2 ℂ (L2 Ω) (GradientL2 Ω)).domRestrict (H1 Ω)

theorem H1.value_injective (Ω : Opens Point) : Function.Injective (value Ω) := by
  intro u v huv
  change u.val.fst = v.val.fst at huv
  have hu : IsWeakGradient u.val.fst u.val.snd := u.property
  have hv : IsWeakGradient v.val.fst v.val.snd := v.property
  exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext huv (hu.unique (huv.symm ▸ hv))))

set_option maxHeartbeats 500000 in
/-- Integration by parts against a compactly supported real test function. -/
theorem smooth_test_integration_by_parts {Ω : Opens Point} {f : Point → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 2) (φ : 𝓓(Ω, ℝ)) :
    (∫ x in (Ω : Set Point), testPartial i φ x • f x) =
      -(∫ x in (Ω : Set Point), φ x • fderiv ℝ f x (EuclideanSpace.single i 1)) := by
  let e : Point := EuclideanSpace.single i 1
  have hf' : Continuous (fun x => fderiv ℝ f x e) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have h₁ : (∫ x in (Ω : Set Point), testPartial i φ x • f x) =
      ∫ x, fderiv ℝ φ x e • f x := by
    calc
      _ = ∫ x, testPartial i φ x • f x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => by simp [(testPartial i φ).zero_on_compl hx])
      _ = _ := by simp only [testPartial_apply, e]
  have h₂ : (∫ x in (Ω : Set Point), φ x • fderiv ℝ f x e) =
      ∫ x, φ x • fderiv ℝ f x e :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [φ.zero_on_compl hx])
  have hφ' : Integrable (fun x => fderiv ℝ φ x e • f x) volume := by
    change Integrable (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) • f x) volume
    simp_rw [← testPartial_apply i φ]
    exact ((testPartial i φ).continuous.smul hf.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.smul_right (testPartial i φ).hasCompactSupport)
  have hφf' : Integrable (fun x => φ x • fderiv ℝ f x e) volume :=
    (φ.continuous.smul hf').integrable_of_hasCompactSupport φ.hasCompactSupport.smul_right
  have hφf : Integrable (fun x => φ x • f x) volume :=
    (φ.continuous.smul hf.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.smul_right
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) (𝕜 := ℝ)
    (f := (φ : Point → ℝ)) (g := f) (v := e) hφ' hφf' hφf
    (fun _ _ => φ.contDiff.differentiable (by simp) _) (fun _ _ => hf.differentiable (by simp) _)
  rw [h₁, h₂, h, neg_neg]

theorem isWeakGradient_ofSmooth {Ω : Opens Point} {f : Point → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (h₀ : MemLp f 2 (volume.restrict (Ω : Set Point)))
    (h₁ : ∀ i : Fin 2, MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) 2
      (volume.restrict (Ω : Set Point))) :
    IsWeakGradient (h₀.toLp f) (WithLp.toLp 2 (fun i => (h₁ i).toLp _)) := by
  let u := h₀.toLp f
  let g (i : Fin 2) := (h₁ i).toLp _
  change IsWeakGradient u (WithLp.toLp 2 g)
  refine isWeakGradient_iff_integral.mpr (fun i φ => ?_)
  change (∫ x in (Ω : Set Point), fderiv ℝ φ x (EuclideanSpace.single i 1) • u x) =
    -(∫ x in (Ω : Set Point), φ x • g i x)
  simp_rw [← testPartial_apply i φ]
  calc
    (∫ x in (Ω : Set Point), testPartial i φ x • u x) =
        ∫ x in (Ω : Set Point), testPartial i φ x • f x :=
      integral_congr_ae (h₀.coeFn_toLp.mono fun _ hx => congrArg _ hx)
    _ = -(∫ x in (Ω : Set Point), φ x • fderiv ℝ f x (EuclideanSpace.single i 1)) :=
      smooth_test_integration_by_parts hf i φ
    _ = -(∫ x in (Ω : Set Point), φ x • g i x) :=
      congrArg Neg.neg (integral_congr_ae ((h₁ i).coeFn_toLp.symm.mono fun _ hx => congrArg _ hx))

/-- A smooth function with square-integrable value and partial derivatives, represented in `H¹`. -/
def H1.ofSmooth {Ω : Opens Point} {f : Point → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (h₀ : MemLp f 2 (volume.restrict (Ω : Set Point)))
    (h₁ : ∀ i : Fin 2, MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) 2
      (volume.restrict (Ω : Set Point))) : H1 Ω :=
  ⟨WithLp.toLp 2 (h₀.toLp f, WithLp.toLp 2 (fun i => (h₁ i).toLp _)),
    isWeakGradient_ofSmooth hf h₀ h₁⟩

theorem testPartial_memLp {Ω : Opens Point} (φ : 𝓓(Ω, ℂ)) (i : Fin 2) :
    MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) 2 (volume.restrict (Ω : Set Point)) := by
  simp_rw [← testPartial_apply i φ]
  exact ((testPartial i φ).continuous.memLp_of_hasCompactSupport (testPartial i φ).hasCompactSupport).restrict _

theorem test_memLp {Ω : Opens Point} (φ : 𝓓(Ω, ℂ)) :
    MemLp (φ : Point → ℂ) 2 (volume.restrict (Ω : Set Point)) :=
  (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict _

/-- The Sobolev class of a smooth compactly supported test function. -/
def H1.ofTest {Ω : Opens Point} (φ : 𝓓(Ω, ℂ)) : H1 Ω :=
  ofSmooth φ.contDiff (test_memLp φ) (testPartial_memLp φ)

theorem H1.value_ofTest {Ω : Opens Point} (φ : 𝓓(Ω, ℂ)) :
    H1.value Ω (ofTest φ) = (test_memLp φ).toLp _ := rfl

/-- Embed a real test function into the complex test space. -/
def complexTest {Ω : Opens Point} (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℂ) :=
  TestFunction.postcompCLM Complex.ofRealCLM φ

theorem value_of_complexTest {Ω : Opens Point} (φ : 𝓓(Ω, ℝ)) :
    H1.value Ω (H1.ofTest (complexTest φ)) = realTestValue φ := by
  rw [H1.value_ofTest]
  apply Lp.ext
  filter_upwards [(test_memLp (complexTest φ)).coeFn_toLp, (realTest_memLp φ).coeFn_toLp]
    with x hx hy
  change ((test_memLp (complexTest φ)).toLp _ : L2 Ω) x = (realTest_memLp φ).toLp _ x
  rw [hx, hy]
  simp [complexTest, TestFunction.postcompCLM_apply]

/-- The space `H¹₀(Ω)`, the closure in `H¹(Ω)` of smooth compactly supported functions. -/
def H10 (Ω : Opens Point) : Submodule ℂ (H1 Ω) :=
  (Submodule.span ℂ (Set.range (H1.ofTest (Ω := Ω)))).topologicalClosure

theorem H1.ofTest_mem_H10 {Ω : Opens Point} (φ : 𝓓(Ω, ℂ)) : H1.ofTest φ ∈ H10 Ω :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, rfl⟩)

instance (Ω : Opens Point) : CompleteSpace (H10 Ω) :=
  (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe

/-- The inclusion of `H¹₀(Ω)` into `L²(Ω)`. -/
def H10.value (Ω : Opens Point) : H10 Ω →L[ℂ] L2 Ω := (H1.value Ω).domRestrict (H10 Ω)

theorem H10.denseRange_value (Ω : Opens Point) : DenseRange (H10.value Ω) := by
  change Dense ((H10.value Ω).toLinearMap.range : Set (L2 Ω))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  apply eq_of_inner_realTestValue
  intro φ
  rw [inner_zero_right, ← value_of_complexTest φ]
  exact (Submodule.mem_orthogonal _ _).mp hf _
    ⟨⟨H1.ofTest (complexTest φ), H1.ofTest_mem_H10 _⟩, rfl⟩

theorem H1.denseRange_value (Ω : Opens Point) : DenseRange (H1.value Ω) := by
  apply (H10.denseRange_value Ω).mono
  rintro _ ⟨u, rfl⟩
  exact ⟨(u : H1 Ω), rfl⟩

end PlanarEigenvalueComparison
