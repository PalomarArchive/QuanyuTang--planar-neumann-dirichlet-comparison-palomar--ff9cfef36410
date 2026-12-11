/- Generated from PlanarEigenvalueComparison/Definitions.lean by scripts/update-challenge.py. -/
/-
The Lipschitz chart and weak-gradient definitions are adapted from the
Neumann eigenvalue product formalization of Quanyu Tang and Zuoqin Wang
(Apache-2.0).
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith

/-!
# Definitions for the planar Neumann–Dirichlet comparison

The proof imports this module. The standalone Palomar Challenge includes
the same definitions so both elaborate in the same import environment.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace

namespace PlanarEigenvalueComparison

/-! ## Domains and form spaces -/

/-- The Euclidean plane with its usual inner product and Lebesgue measure. -/
abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- The coordinates tangential to the chosen graph direction. -/
def tangent (k : Fin 2) (x : Point) : EuclideanSpace ℝ {j : Fin 2 // j ≠ k} :=
  WithLp.toLp 2 (fun j => x j.val)

/-- At each boundary point the set is locally the strict epigraph of a Lipschitz
function after translation and an orthogonal change of coordinates. -/
def HasLipschitzBoundary (Ω : Set Point) : Prop :=
  ∀ p ∈ frontier Ω,
    ∃ (e : Point ≃ₗᵢ[ℝ] Point) (k : Fin 2) (r : ℝ) (K : NNReal)
      (g : EuclideanSpace ℝ {j : Fin 2 // j ≠ k} → ℝ),
      0 < r ∧ g 0 = 0 ∧ LipschitzOnWith K g (Metric.ball 0 r) ∧
        ∀ x ∈ Metric.ball p r, x ∈ Ω ↔ g (tangent k (e (x - p))) < (e (x - p)) k

/-- A nonempty bounded Lipschitz open set, in the plane. -/
def IsBoundedLipschitzOpenSet (Ω : Set Point) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ HasLipschitzBoundary Ω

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

/-- The inclusion of `H¹(Ω)` into `L²(Ω)`. -/
def H1.value (Ω : Opens Point) : H1 Ω →L[ℂ] L2 Ω :=
  (WithLp.fstL 2 ℂ (L2 Ω) (GradientL2 Ω)).domRestrict (H1 Ω)

/-- The distributional gradient as a continuous linear map on `H¹(Ω)`. -/
def H1.gradient (Ω : Opens Point) : H1 Ω →L[ℂ] GradientL2 Ω :=
  (WithLp.sndL 2 ℂ (L2 Ω) (GradientL2 Ω)).domRestrict (H1 Ω)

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

/-- The space `H¹₀(Ω)`, the closure in `H¹(Ω)` of smooth compactly supported functions. -/
def H10 (Ω : Opens Point) : Submodule ℂ (H1 Ω) :=
  (Submodule.span ℂ (Set.range (H1.ofTest (Ω := Ω)))).topologicalClosure

/-! ## Weak Laplace eigenvalues -/

/-- The `L²` mass form of two Sobolev functions. -/
def mass (Ω : Opens Point) : H1 Ω →ₗ⋆[ℂ] H1 Ω →ₗ[ℂ] ℂ :=
  let j := (H1.value Ω).toLinearMap
  ((innerₛₗ ℂ).comp j).compl₂ j

/-- The energy form of the nonnegative Laplacian, given by the `L²` inner
product of the two weak gradients. -/
def energy (Ω : Opens Point) : H1 Ω →ₗ⋆[ℂ] H1 Ω →ₗ[ℂ] ℂ :=
  let j := (H1.gradient Ω).toLinearMap
  ((innerₛₗ ℂ).comp j).compl₂ j

/-- The Helmholtz form `a(u,v) - s ⟪u,v⟫` at real energy `s`. -/
def helmholtzForm (Ω : Opens Point) (s : ℝ) : H1 Ω →ₗ⋆[ℂ] H1 Ω →ₗ[ℂ] ℂ :=
  energy Ω - (s : ℂ) • mass Ω

/-- The eigenspace at energy `s` of the weak Laplacian with form domain `V`. -/
def eigenspace {Ω : Opens Point} (V : Submodule ℂ (H1 Ω)) (s : ℝ) : Submodule ℂ (H1 Ω) :=
  V ⊓ V.orthogonalBilin (helmholtzForm Ω s)

/-- The span of weak eigenspaces whose eigenvalues do not exceed `s`. Its
complex rank counts these eigenvalues with multiplicity in the discrete spectrum. -/
def eigenvalueSubspaceLE {Ω : Opens Point} (V : Submodule ℂ (H1 Ω)) (s : ℝ) :
    Submodule ℂ (H1 Ω) := ⨆ r : Iic s, eigenspace V r

/-- For positive `k`, the `k`-th weak eigenvalue counted with multiplicity. The
threshold is the infimum of levels at which the sum of eigenspaces has rank at least `k`. -/
def orderedEigenvalue {Ω : Opens Point} (V : Submodule ℂ (H1 Ω)) (k : ℕ) : ℝ :=
  sInf {s : ℝ | (k : Cardinal) ≤ Module.rank ℂ (eigenvalueSubspaceLE V s)}

/-- The Dirichlet eigenvalue with one-based index `k ≥ 1`. -/
def dirichletEigenvalue (Ω : Opens Point) (k : ℕ) : ℝ := orderedEigenvalue (H10 Ω) k

/-- The Neumann eigenvalue with one-based index `k ≥ 1`, including the zero mode. -/
def neumannEigenvalue (Ω : Opens Point) (k : ℕ) : ℝ := orderedEigenvalue (⊤ : Submodule ℂ (H1 Ω)) k

end PlanarEigenvalueComparison

open PlanarEigenvalueComparison

namespace PalomarPlanarComparison

/-- The strict two-place shift for the Neumann and Dirichlet spectra on a
nonempty bounded planar Lipschitz open set, indexed from one with multiplicity. -/
theorem main_result (Ω : Opens Point) (hΩ : IsBoundedLipschitzOpenSet (Ω : Set Point)) (k : ℕ) (hk : 1 ≤ k) :
    neumannEigenvalue Ω (k + 2) < dirichletEigenvalue Ω k := by
  sorry

end PalomarPlanarComparison
