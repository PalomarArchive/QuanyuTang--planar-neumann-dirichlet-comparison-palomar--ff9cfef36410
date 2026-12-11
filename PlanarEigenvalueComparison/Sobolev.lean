module

public import PlanarEigenvalueComparison.Domain
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic

/-! # The weak Sobolev spaces on open subsets of the plane -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace

namespace PlanarEigenvalueComparison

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

theorem H1.value_injective (Ω : Opens Point) : Function.Injective (value Ω) := by
  intro u v huv
  change u.val.fst = v.val.fst at huv
  have hu : IsWeakGradient u.val.fst u.val.snd := u.property
  have hv : IsWeakGradient v.val.fst v.val.snd := v.property
  exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext huv (hu.unique (huv.symm ▸ hv))))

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
