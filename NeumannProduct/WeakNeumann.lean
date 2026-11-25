module

public import NeumannProduct.Geometry
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Tactic.NormNum

/-!
# The real weak Neumann problem in Euclidean space

`H1Graph Ω` is the closed graph of the distributional gradient in the product
of the real `L²(Ω)` spaces for the function and its partial derivatives.
The mass form, energy form, and weak eigenfunction equation use this graph.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped BigOperators Distributions InnerProductSpace

namespace NeumannProduct

variable {n : ℕ}

/-- Real square-integrable functions on `Ω`, with respect to restricted Lebesgue measure. -/
abbrev L2 (Ω : Opens (Point n)) := Lp ℝ 2 (volume.restrict (Ω : Set (Point n)))

/-- A Hilbert product of the spaces for the partial derivatives. -/
abbrev GradientL2 (Ω : Opens (Point n)) := PiLp 2 (fun _ : Fin n => L2 Ω)

/-- The Hilbert product for the graph of the gradient. -/
abbrev SobolevAmbient (Ω : Opens (Point n)) := WithLp 2 (L2 Ω × GradientL2 Ω)

/-- A smooth compactly supported test function is square-integrable. -/
theorem testMemLp {Ω : Opens (Point n)} (φ : 𝓓(Ω, ℝ)) :
    MemLp (φ : Point n → ℝ) 2 (volume.restrict (Ω : Set (Point n))) :=
  (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict _

/-- The class in `L²(Ω)` represented by a test function. -/
def testLp {Ω : Opens (Point n)} (φ : 𝓓(Ω, ℝ)) : L2 Ω := (testMemLp φ).toLp _

private def testPartial {Ω : Opens (Point n)} (i : Fin n) (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ

private theorem testPartial_eq_lineDeriv {Ω : Opens (Point n)} (i : Fin n) (φ : 𝓓(Ω, ℝ)) (x : Point n) :
    testPartial i φ x = lineDeriv ℝ φ x (EuclideanSpace.single i 1) := by
  unfold testPartial
  exact TestFunction.lineDerivCLM_apply_of_le (by simp)

private theorem testPartial_apply {Ω : Opens (Point n)} (i : Fin n) (φ : 𝓓(Ω, ℝ)) (x : Point n) :
    testPartial i φ x = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  rw [testPartial_eq_lineDeriv, (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]

theorem inner_testLp {Ω : Opens (Point n)} (φ : 𝓓(Ω, ℝ)) (u : L2 Ω) :
    ⟪u, testLp φ⟫_ℝ = ∫ x in (Ω : Set (Point n)), u x * φ x := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(testMemLp φ).coeFn_toLp] with x hx
  simp only [testLp, hx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

/-- The distributional partial derivatives of `u` are represented by the components of `g`. -/
def IsWeakGradient {Ω : Opens (Point n)} (u : L2 Ω) (g : GradientL2 Ω) : Prop :=
  ∀ (i : Fin n) (φ : 𝓓(Ω, ℝ)),
    (∫ x in (Ω : Set (Point n)), u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
    -(∫ x in (Ω : Set (Point n)), g i x * φ x)

private theorem isWeakGradient_iff_inner {Ω : Opens (Point n)} {u : L2 Ω} {g : GradientL2 Ω} :
    IsWeakGradient u g ↔
      ∀ (i : Fin n) (φ : 𝓓(Ω, ℝ)), ⟪u, testLp (testPartial i φ)⟫_ℝ = -⟪g i, testLp φ⟫_ℝ := by
  simp only [IsWeakGradient, inner_testLp, testPartial_apply]

/-- Pairing the weak gradient with any direction gives the corresponding distributional
directional derivative. -/
theorem IsWeakGradient.integral_directional {Ω : Opens (Point n)} {u : L2 Ω} {g : GradientL2 Ω}
    (h : IsWeakGradient u g) (φ : 𝓓(Ω, ℝ)) (v : Point n) :
    (∫ x in (Ω : Set (Point n)), u x * fderiv ℝ φ x v) =
      -(∑ i, v i * ∫ x in (Ω : Set (Point n)), g i x * φ x) := by
  let e (i : Fin n) := EuclideanSpace.single i (1 : ℝ)
  have he : ∑ i, v i • e i = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, e] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  have hlp (i : Fin n) : MemLp (fun x => fderiv ℝ φ x (e i)) 2 (volume.restrict (Ω : Set (Point n))) := by
    rw [show (fun x => fderiv ℝ φ x (e i)) = (testPartial i φ : Point n → ℝ) from
      funext (fun x => (testPartial_apply i φ x).symm)]
    exact testMemLp _
  have hl (i : Fin n) : Integrable (fun x => v i * (u x * fderiv ℝ φ x (e i)))
      (volume.restrict (Ω : Set (Point n))) :=
    ((Lp.memLp u).integrable_mul (hlp i)).const_mul _
  have hleft (x : Point n) : u x * fderiv ℝ φ x v = ∑ i, v i * (u x * fderiv ℝ φ x (e i)) := by
    nth_rw 1 [← he]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_left_comm (u x)]
  simp only [hleft, integral_finsetSum Finset.univ (fun i _ => hl i), integral_const_mul]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [h i φ, mul_neg]

private theorem eq_of_inner_testLp {Ω : Opens (Point n)} {u v : L2 Ω}
    (h : ∀ φ : 𝓓(Ω, ℝ), ⟪u, testLp φ⟫_ℝ = ⟪v, testLp φ⟫_ℝ) : u = v := by
  have hloc (w : L2 Ω) : LocallyIntegrableOn (w : Point n → ℝ) (Ω : Set (Point n)) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp w).locallyIntegrable (by norm_num))
  have hdist : Distribution.ofFun Ω (u : Point n → ℝ) volume ⊤ =
      Distribution.ofFun Ω (v : Point n → ℝ) volume ⊤ := by
    ext φ
    rw [Distribution.ofFun_apply (hloc u), Distribution.ofFun_apply (hloc v)]
    have hrestrict (w : L2 Ω) : (∫ x, φ x • w x) = ∫ x in (Ω : Set (Point n)), w x * φ x := by
      simp_rw [smul_eq_mul, mul_comm (φ _)]
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [φ.zero_on_compl hx]
    rw [hrestrict u, hrestrict v, ← inner_testLp, ← inner_testLp]
    exact h φ
  exact Lp.ext (Distribution.ofFun_injective (hloc u) (hloc v) hdist)

/-- The linear map taking test functions to their classes in `L²(Ω)`. -/
def testLpLinear (Ω : Opens (Point n)) : 𝓓(Ω, ℝ) →ₗ[ℝ] L2 Ω where
  toFun := testLp
  map_add' φ ψ := by
    apply Lp.ext
    filter_upwards [(testMemLp (φ + ψ)).coeFn_toLp, (testMemLp φ).coeFn_toLp,
      (testMemLp ψ).coeFn_toLp, Lp.coeFn_add (testLp φ) (testLp ψ)] with x h₁ h₂ h₃ h₄
    change (testMemLp (φ + ψ)).toLp _ x = (testLp φ + testLp ψ) x
    rw [h₁, h₄]
    change (φ + ψ) x = (testMemLp φ).toLp _ x + (testMemLp ψ).toLp _ x
    rw [h₂, h₃]
    rfl
  map_smul' c φ := by
    apply Lp.ext
    filter_upwards [(testMemLp (c • φ)).coeFn_toLp, (testMemLp φ).coeFn_toLp,
      Lp.coeFn_smul c (testLp φ)] with x h₁ h₂ h₃
    change (testMemLp (c • φ)).toLp _ x = (c • testLp φ) x
    rw [h₁, h₃]
    change (c • φ) x = c • ((testMemLp φ).toLp _ x)
    rw [h₂]
    rfl

/-- Smooth compactly supported test functions are dense in `L²(Ω)`. -/
theorem denseRange_testLp (Ω : Opens (Point n)) : DenseRange (testLpLinear Ω) := by
  change Dense ((testLpLinear Ω).range : Set (L2 Ω))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro u hu
  apply eq_of_inner_testLp
  intro φ
  rw [inner_zero_left]
  exact (Submodule.mem_orthogonal' _ _).1 hu _ ⟨φ, rfl⟩

theorem IsWeakGradient.unique {Ω : Opens (Point n)} {u : L2 Ω} {g h : GradientL2 Ω}
    (hg : IsWeakGradient u g) (hh : IsWeakGradient u h) : g = h := by
  ext i
  have heq : g i = h i := eq_of_inner_testLp fun φ =>
    neg_injective (((isWeakGradient_iff_inner.mp hg) i φ).symm.trans ((isWeakGradient_iff_inner.mp hh) i φ))
  rw [heq]

private theorem isWeakGradient_zero (Ω : Opens (Point n)) :
    IsWeakGradient (0 : L2 Ω) (0 : GradientL2 Ω) := by
  rw [isWeakGradient_iff_inner]
  intro i φ
  simp

/-- The weak Sobolev space as a submodule of the Hilbert space of function-gradient pairs. -/
def H1Graph (Ω : Opens (Point n)) : Submodule ℝ (SobolevAmbient Ω) where
  carrier := {p | IsWeakGradient p.fst p.snd}
  zero_mem' := by
    exact isWeakGradient_zero Ω
  add_mem' := by
    intro x y hx hy
    change IsWeakGradient x.fst x.snd at hx
    change IsWeakGradient y.fst y.snd at hy
    change IsWeakGradient (x + y).fst (x + y).snd
    rw [isWeakGradient_iff_inner] at hx hy ⊢
    intro i φ
    change ⟪x.fst + y.fst, testLp (testPartial i φ)⟫_ℝ = -⟪x.snd i + y.snd i, testLp φ⟫_ℝ
    rw [inner_add_left, inner_add_left, hx i φ, hy i φ, neg_add]
  smul_mem' := by
    intro c x hx
    change IsWeakGradient x.fst x.snd at hx
    change IsWeakGradient (c • x).fst (c • x).snd
    rw [isWeakGradient_iff_inner] at hx ⊢
    intro i φ
    change ⟪c • x.fst, testLp (testPartial i φ)⟫_ℝ = -⟪c • x.snd i, testLp φ⟫_ℝ
    simp only [real_inner_smul_left, hx i φ, mul_neg]

/-- The defining distributional identities are preserved under strong `L²` convergence. -/
theorem isClosed_H1Graph (Ω : Opens (Point n)) : IsClosed (H1Graph Ω : Set (SobolevAmbient Ω)) := by
  change IsClosed {p : SobolevAmbient Ω | IsWeakGradient p.fst p.snd}
  simp only [isWeakGradient_iff_inner, Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun φ => ?_
  have hc : Continuous (fun p : SobolevAmbient Ω => p.snd i) :=
    ((PiLp.proj 2 _ i : GradientL2 Ω →L[ℝ] L2 Ω).continuous).comp
      (WithLp.continuous_snd 2 (L2 Ω) (GradientL2 Ω))
  exact isClosed_eq ((WithLp.continuous_fst 2 (L2 Ω) (GradientL2 Ω)).inner continuous_const)
    (hc.inner continuous_const).neg

instance (Ω : Opens (Point n)) : CompleteSpace (H1Graph Ω) :=
  (isClosed_H1Graph Ω).isComplete.completeSpace_coe

/-- The inclusion of the Sobolev space into the space of square-integrable functions. -/
def H1Graph.value (Ω : Opens (Point n)) : H1Graph Ω →L[ℝ] L2 Ω :=
  (WithLp.fstL 2 ℝ (L2 Ω) (GradientL2 Ω)).domRestrict (H1Graph Ω)

/-- The gradient as a continuous linear map on the Sobolev space. -/
def H1Graph.gradient (Ω : Opens (Point n)) : H1Graph Ω →L[ℝ] GradientL2 Ω :=
  (WithLp.sndL 2 ℝ (L2 Ω) (GradientL2 Ω)).domRestrict (H1Graph Ω)

theorem H1Graph.value_injective (Ω : Opens (Point n)) : Function.Injective (H1Graph.value Ω) := by
  intro u v huv
  change u.val.fst = v.val.fst at huv
  have hu : IsWeakGradient u.val.fst u.val.snd := u.property
  have hv : IsWeakGradient v.val.fst v.val.snd := v.property
  have hh := hu.unique (huv.symm ▸ hv)
  apply Subtype.ext
  exact WithLp.ofLp_injective 2 (Prod.ext huv hh)

/-- Integration by parts between a Lipschitz function and a smooth test function on `Ω`. -/
theorem integration_by_parts_lipschitz {Ω : Opens (Point n)} {f : Point n → ℝ}
    {K : NNReal} (hf : LipschitzWith K f) (φ : 𝓓(Ω, ℝ)) (i : Fin n) :
    (∫ x in (Ω : Set (Point n)), f x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
    -(∫ x in (Ω : Set (Point n)), lineDeriv ℝ f x (EuclideanSpace.single i 1) * φ x) := by
  obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport φ.contDiff (by simp)
  let v : Point n := EuclideanSpace.single i 1
  have h := hf.integral_lineDeriv_mul_eq (μ := volume) hD φ.hasCompactSupport v
  have hder (x : Point n) : lineDeriv ℝ φ x (-v) = -(fderiv ℝ φ x v) := by
    rw [(φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv, map_neg]
  simp_rw [hder, neg_mul, mul_comm (fderiv ℝ (φ : Point n → ℝ) _ v), integral_neg] at h
  have hleft : (∫ x in (Ω : Set (Point n)), f x * fderiv ℝ φ x v) =
      ∫ x, f x * fderiv ℝ φ x v := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [show fderiv ℝ φ x v = testPartial i φ x from (testPartial_apply i φ x).symm]
    simp [(testPartial i φ).zero_on_compl hx]
  have hright : (∫ x in (Ω : Set (Point n)), lineDeriv ℝ f x v * φ x) =
      ∫ x, lineDeriv ℝ f x v * φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [φ.zero_on_compl hx]
  change (∫ x in (Ω : Set (Point n)), f x * fderiv ℝ φ x v) = _
  rw [hleft, hright, h, neg_neg]

/-- A Lipschitz function and its square-integrable line derivatives, viewed as a Sobolev function. -/
def H1Graph.ofLipschitz {Ω : Opens (Point n)} {f : Point n → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (h₀ : MemLp f 2 (volume.restrict (Ω : Set (Point n))))
    (h₁ : ∀ i : Fin n, MemLp (fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1)) 2
      (volume.restrict (Ω : Set (Point n)))) : H1Graph Ω := by
  refine ⟨WithLp.toLp 2 (h₀.toLp f, WithLp.toLp 2 (fun i => (h₁ i).toLp _)), ?_⟩
  intro i φ
  have hLeft : (∫ x in (Ω : Set (Point n)), h₀.toLp f x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      ∫ x in (Ω : Set (Point n)), f x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    apply integral_congr_ae
    filter_upwards [h₀.coeFn_toLp] with x hx
    rw [hx]
  have hRight : (∫ x in (Ω : Set (Point n)), (h₁ i).toLp _ x * φ x) =
      ∫ x in (Ω : Set (Point n)), lineDeriv ℝ f x (EuclideanSpace.single i 1) * φ x := by
    apply integral_congr_ae
    filter_upwards [(h₁ i).coeFn_toLp] with x hx
    rw [hx]
  exact hLeft.trans ((integration_by_parts_lipschitz hf φ i).trans (congrArg Neg.neg hRight.symm))

private theorem exists_testFunction_value {Ω : Opens (Point n)} (φ : 𝓓(Ω, ℝ)) :
    ∃ u : H1Graph Ω, H1Graph.value Ω u = testLp φ := by
  obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport φ.contDiff (by simp)
  have h₁ (i : Fin n) : MemLp (fun x => lineDeriv ℝ φ x (EuclideanSpace.single i 1)) 2
      (volume.restrict (Ω : Set (Point n))) := by
    rw [show (fun x => lineDeriv ℝ φ x (EuclideanSpace.single i 1)) = (testPartial i φ : Point n → ℝ)
      from funext (fun x => (testPartial_eq_lineDeriv i φ x).symm)]
    exact testMemLp (testPartial i φ)
  exact ⟨H1Graph.ofLipschitz hD (testMemLp φ) h₁, rfl⟩

theorem H1Graph.denseRange_value (Ω : Opens (Point n)) : DenseRange (H1Graph.value Ω) := by
  apply (denseRange_testLp Ω).mono
  rintro _ ⟨φ, rfl⟩
  exact exists_testFunction_value φ

/-- The mass form of the weak Neumann problem. -/
def neumannMass {Ω : Opens (Point n)} (u v : H1Graph Ω) : ℝ := ⟪u.val.fst, v.val.fst⟫_ℝ

/-- The energy form of the weak Neumann problem. -/
def neumannEnergy {Ω : Opens (Point n)} (u v : H1Graph Ω) : ℝ := ⟪u.val.snd, v.val.snd⟫_ℝ

/-- A weak eigenfunction is a nonzero Sobolev function satisfying the variational identity
against every function of `H¹(Ω)`. -/
def IsWeakNeumannEigenfunction {Ω : Opens (Point n)} (μ : ℝ) (u : H1Graph Ω) : Prop :=
  u.val.fst ≠ 0 ∧ ∀ v : H1Graph Ω, neumannEnergy u v = μ * neumannMass u v

theorem neumannMass_eq_integral {Ω : Opens (Point n)} (u v : H1Graph Ω) :
    neumannMass u v = ∫ x in (Ω : Set (Point n)), u.val.fst x * v.val.fst x := by
  simp only [neumannMass, MeasureTheory.L2.inner_def, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

theorem neumannEnergy_eq_sum_integral {Ω : Opens (Point n)} (u v : H1Graph Ω) :
    neumannEnergy u v = ∑ i, ∫ x in (Ω : Set (Point n)), u.val.snd i x * v.val.snd i x := by
  simp only [neumannEnergy, PiLp.inner_apply, MeasureTheory.L2.inner_def, RCLike.inner_apply,
    RCLike.conj_to_real, mul_comm]

end NeumannProduct
