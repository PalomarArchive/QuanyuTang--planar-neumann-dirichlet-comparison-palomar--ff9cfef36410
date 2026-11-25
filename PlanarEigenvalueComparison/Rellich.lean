module

public import PlanarEigenvalueComparison.Sobolev
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import NeumannProduct.Rellich
import NeumannProduct.WeakConstancy
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.NormNum

/-! # Compactness of the complex Sobolev embedding

The real and imaginary parts reduce the compactness proof to the real inward-shift
cover and mollification argument in the Neumann eigenvalue product development.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions

namespace PlanarEigenvalueComparison

private abbrev domainMeasure (Ω : Opens Point) := volume.restrict (Ω : Set Point)

private def scalarPart (Ω : Opens Point) (L : ℂ →L[ℝ] ℝ) : L2 Ω →L[ℝ] NeumannProduct.L2 Ω :=
  L.compLpL 2 (μ := domainMeasure Ω)

private theorem test_integral_scalarPart {Ω : Opens Point} (L : ℂ →L[ℝ] ℝ)
    (φ : 𝓓(Ω, ℝ)) (u : L2 Ω) :
    (∫ x in (Ω : Set Point), scalarPart Ω L u x * φ x) =
      L (∫ x in (Ω : Set Point), φ x • u x) := by
  have hloc : LocallyIntegrable (u : Point → ℂ) (domainMeasure Ω) :=
    (Lp.memLp u).locallyIntegrable (by norm_num)
  rw [← L.integral_comp_comm
    (hloc.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport)]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLp u] with x hx
  change L.compLp u x * φ x = L (φ x • u x)
  rw [hx, map_smul, smul_eq_mul, mul_comm]

private def gradientPart (Ω : Opens Point) (L : ℂ →L[ℝ] ℝ) :
    GradientL2 Ω →L[ℝ] NeumannProduct.GradientL2 Ω :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => NeumannProduct.L2 Ω)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 =>
      (scalarPart Ω L).comp (PiLp.proj 2 (fun _ : Fin 2 => L2 Ω) i))

private def ambientPart (Ω : Opens Point) (L : ℂ →L[ℝ] ℝ) :
    SobolevAmbient Ω →L[ℝ] NeumannProduct.SobolevAmbient Ω :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (NeumannProduct.L2 Ω)
    (NeumannProduct.GradientL2 Ω)).symm.toContinuousLinearMap.comp
    (((scalarPart Ω L).comp (WithLp.fstL 2 ℝ (L2 Ω) (GradientL2 Ω))).prod
      ((gradientPart Ω L).comp (WithLp.sndL 2 ℝ (L2 Ω) (GradientL2 Ω))))

private theorem ambientPart_mem (Ω : Opens Point) (L : ℂ →L[ℝ] ℝ) (u : H1 Ω) :
    ambientPart Ω L (u : SobolevAmbient Ω) ∈ NeumannProduct.H1Graph Ω := by
  intro i φ
  change (∫ x in (Ω : Set Point), scalarPart Ω L u.val.fst x *
      fderiv ℝ φ x (EuclideanSpace.single i 1)) =
    -(∫ x in (Ω : Set Point), scalarPart Ω L (u.val.snd i) x * φ x)
  simp_rw [← testPartial_apply i φ]
  rw [test_integral_scalarPart, test_integral_scalarPart]
  simp_rw [testPartial_apply i φ]
  have hu : IsWeakGradient u.val.fst u.val.snd := u.property
  rw [isWeakGradient_iff_integral.mp hu i φ, map_neg]

private def sobolevPart (Ω : Opens Point) (L : ℂ →L[ℝ] ℝ) : H1 Ω →L[ℝ] NeumannProduct.H1Graph Ω :=
  ((ambientPart Ω L).comp ((H1 Ω).subtypeL.restrictScalars ℝ)).codRestrict
    (NeumannProduct.H1Graph Ω) (ambientPart_mem Ω L)

private theorem value_sobolevPart (Ω : Opens Point) (L : ℂ →L[ℝ] ℝ) (u : H1 Ω) :
    NeumannProduct.H1Graph.value Ω (sobolevPart Ω L u) = scalarPart Ω L (H1.value Ω u) := rfl

/-- The embedding `H¹(Ω) → L²(Ω)` is compact for every bounded Lipschitz open set. -/
theorem H1.isCompactOperator_value (Ω : Opens Point) (hb : Bornology.IsBounded (Ω : Set Point))
    (hLip : HasLipschitzBoundary (Ω : Set Point)) : IsCompactOperator (H1.value Ω) := by
  have hreal := NeumannProduct.H1Graph.isCompactOperator_value (n := 2) Ω hb hLip
  let realInclusion : NeumannProduct.L2 Ω →L[ℝ] L2 Ω :=
    Complex.ofRealCLM.compLpL 2 (μ := domainMeasure Ω)
  let imagInclusion : NeumannProduct.L2 Ω →L[ℝ] L2 Ω :=
    (Complex.I • Complex.ofRealCLM).compLpL 2 (μ := domainMeasure Ω)
  have h₁ := (hreal.comp_clm (sobolevPart Ω Complex.reCLM)).clm_comp realInclusion
  have h₂ := (hreal.comp_clm (sobolevPart Ω Complex.imCLM)).clm_comp imagInclusion
  have heq : (fun u : H1 Ω => realInclusion (NeumannProduct.H1Graph.value Ω
      (sobolevPart Ω Complex.reCLM u))) +
      (fun u : H1 Ω => imagInclusion (NeumannProduct.H1Graph.value Ω
      (sobolevPart Ω Complex.imCLM u))) = H1.value Ω := by
    funext u
    simp only [Pi.add_apply, value_sobolevPart]
    let z := H1.value Ω u
    let x := scalarPart Ω Complex.reCLM z
    let y := scalarPart Ω Complex.imCLM z
    change realInclusion x + imagInclusion y = z
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (realInclusion x) (imagInclusion y),
      Complex.ofRealCLM.coeFn_compLp x, (Complex.I • Complex.ofRealCLM).coeFn_compLp y,
      Complex.reCLM.coeFn_compLp z, Complex.imCLM.coeFn_compLp z] with p hp hRe hIm hx hy
    change realInclusion x p = (x p : ℂ) at hRe
    change imagInclusion y p = Complex.I * (y p : ℂ) at hIm
    change x p = Complex.re (z p) at hx
    change y p = Complex.im (z p) at hy
    rw [hp, Pi.add_apply, hRe, hIm, hx, hy, mul_comm Complex.I]
    exact Complex.re_add_im (z p)
  exact heq ▸ h₁.add h₂

/-- Rellich compactness for the Dirichlet form domain. -/
theorem H10.isCompactOperator_value (Ω : Opens Point) (hb : Bornology.IsBounded (Ω : Set Point))
    (hLip : HasLipschitzBoundary (Ω : Set Point)) : IsCompactOperator (H10.value Ω) :=
  (H1.isCompactOperator_value Ω hb hLip).comp_clm (H10 Ω).subtypeL

/-- A complex weak Sobolev function with zero gradient is constant almost
everywhere on a connected open set. -/
theorem H1.ae_eq_const_of_gradient_eq_zero {Ω : Opens Point} (hconn : IsConnected (Ω : Set Point))
    (u : H1 Ω) (hu : H1.gradient Ω u = 0) :
    ∃ c : ℂ, ∀ᵐ x ∂volume.restrict (Ω : Set Point), H1.value Ω u x = c := by
  have hpart (L : ℂ →L[ℝ] ℝ) : NeumannProduct.IsWeakGradient (scalarPart Ω L (H1.value Ω u)) 0 := by
    have h := (sobolevPart Ω L u).property
    change NeumannProduct.IsWeakGradient (scalarPart Ω L (H1.value Ω u))
      (gradientPart Ω L (H1.gradient Ω u)) at h
    rwa [hu, map_zero] at h
  obtain ⟨a, ha⟩ := NeumannProduct.ae_const_of_weakGradient_zero hconn _ (hpart Complex.reCLM)
  obtain ⟨b, hb⟩ := NeumannProduct.ae_const_of_weakGradient_zero hconn _ (hpart Complex.imCLM)
  refine ⟨(a : ℂ) + (b : ℂ) * Complex.I, ?_⟩
  filter_upwards [ha, hb, Complex.reCLM.coeFn_compLp (H1.value Ω u),
    Complex.imCLM.coeFn_compLp (H1.value Ω u)] with x hx hy hre him
  change (scalarPart Ω Complex.reCLM (H1.value Ω u)) x = (H1.value Ω u x).re at hre
  change (scalarPart Ω Complex.imCLM (H1.value Ω u)) x = (H1.value Ω u x).im at him
  rw [hre] at hx
  rw [him] at hy
  rw [← hx, ← hy]
  exact (Complex.re_add_im (H1.value Ω u x)).symm

end PlanarEigenvalueComparison
