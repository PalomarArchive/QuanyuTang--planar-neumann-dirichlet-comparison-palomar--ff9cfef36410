module

public import PlanarEigenvalueComparison.Sobolev
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Integrating continuous vectors against an amplitude of compact support -/

@[expose] public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace PlanarEigenvalueComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Multiply a vector-valued family on an open set by an amplitude, then
extend the product by zero. -/
def supportedSynthesisIntegrand {U : Opens Point} (u : ↥(U : Set Point) → E) (a : Point → ℂ) (x : Point) : E := by
  classical
  exact if hx : x ∈ (U : Set Point) then a x • u ⟨x, hx⟩ else 0

theorem continuous_supportedSynthesisIntegrand {U : Opens Point} {u : ↥(U : Set Point) → E}
    (hu : Continuous u) {a : Point → ℂ} (ha : Continuous a) (hsub : tsupport a ⊆ (U : Set Point)) :
    Continuous (supportedSynthesisIntegrand u a) := by
  have hU : ContinuousOn (supportedSynthesisIntegrand u a) (U : Set Point) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : Set.domRestrict (U : Set Point) (supportedSynthesisIntegrand u a) =
        fun x : ↥(U : Set Point) => a x • u x := by
      funext x
      simp [supportedSynthesisIntegrand, x.property]
    rw [he]
    exact (ha.comp continuous_subtype_val).smul hu
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ (U : Set Point)
  · exact (hU x hx).continuousAt (U.isOpen.mem_nhds hx)
  · have hx' : x ∉ tsupport a := fun h => hx (hsub h)
    have hz : a =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx'
    exact (continuousAt_const (y := (0 : E))).congr_of_eventuallyEq (hz.mono fun y hy => by
      change supportedSynthesisIntegrand u a y = 0
      by_cases hyU : y ∈ (U : Set Point) <;> simp [supportedSynthesisIntegrand, hyU, hy])

theorem hasCompactSupport_supportedSynthesisIntegrand {U : Opens Point} (u : ↥(U : Set Point) → E)
    {a : Point → ℂ} (ha : HasCompactSupport a) : HasCompactSupport (supportedSynthesisIntegrand u a) := by
  apply ha.mono'
  intro x hx
  by_contra hbad
  have hzero := image_eq_zero_of_notMem_tsupport hbad
  by_cases h : x ∈ (U : Set Point) <;> exact hx (by simp [supportedSynthesisIntegrand, h, hzero])

theorem integrable_supportedSynthesisIntegrand {U : Opens Point} {u : ↥(U : Set Point) → E}
    (hu : Continuous u) {a : Point → ℂ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hsub : tsupport a ⊆ (U : Set Point)) : Integrable (supportedSynthesisIntegrand u a) :=
  (continuous_supportedSynthesisIntegrand hu ha hsub).integrable_of_hasCompactSupport
    (hasCompactSupport_supportedSynthesisIntegrand u hac)

theorem supportedSynthesis_mem_closedSpan {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {U : Opens Point} {u : ↥(U : Set Point) → F} (hu : Continuous u)
    {S : Set (U : Set Point)} (hS : Dense S) {a : Point → ℂ} (ha : Continuous a)
    (hac : HasCompactSupport a) (hsub : tsupport a ⊆ (U : Set Point)) :
    (∫ x, supportedSynthesisIntegrand u a x) ∈ (Submodule.span ℂ (u '' S)).topologicalClosure := by
  let W := (Submodule.span ℂ (u '' S)).topologicalClosure
  have hc : IsClosed (W : Set F) := Submodule.isClosed_topologicalClosure _
  let _ : CompleteSpace W := hc.completeSpace_coe
  have hmem (x : (U : Set Point)) : u x ∈ W := by
    have hsubset : S ⊆ u ⁻¹' (W : Set F) := fun y hy =>
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨y, hy, rfl⟩)
    exact closure_minimal hsubset (hc.preimage hu) (hS x)
  let f := supportedSynthesisIntegrand u a
  have hf (x : Point) : f x ∈ W := by
    by_cases hx : x ∈ (U : Set Point)
    · rw [show f x = a x • u ⟨x, hx⟩ from dif_pos hx]
      exact W.smul_mem (a x) (hmem ⟨x, hx⟩)
    · rw [show f x = 0 from dif_neg hx]
      exact W.zero_mem
  have hI : Integrable f := integrable_supportedSynthesisIntegrand hu ha hac hsub
  apply W.starProjection_eq_self_iff.mp
  rw [← W.starProjection.integral_comp_comm hI]
  exact integral_congr_ae (Eventually.of_forall fun x => W.starProjection_eq_self_iff.mpr (hf x))

end PlanarEigenvalueComparison
