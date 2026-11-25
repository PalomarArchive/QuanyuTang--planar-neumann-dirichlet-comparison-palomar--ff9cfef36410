module

public import PlanarEigenvalueComparison.BoundaryPairing
public import PlanarEigenvalueComparison.ResidueEnergy
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Analytic operations on weak forms -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

theorem isClosed_weakEigenspace {Ω : Opens Point} {V : Submodule ℂ (H1 Ω)}
    (hV : IsClosed (V : Set (H1 Ω))) (s : ℝ) : IsClosed (eigenspace V s : Set (H1 Ω)) := by
  have he : (eigenspace V s : Set (H1 Ω)) = (V : Set (H1 Ω)) ∩
      ⋂ v : V, {u : H1 Ω | helmholtzForm Ω s v.val u = 0} := by
    ext u
    change (u ∈ V ∧ ∀ v ∈ V, helmholtzForm Ω s v u = 0) ↔ _
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall, SetLike.mem_coe]
  rw [he]
  refine hV.inter (isClosed_iInter fun v => isClosed_eq ?_ continuous_const)
  change Continuous (fun u : H1 Ω => energy Ω v.val u - (s : ℂ) * mass Ω v.val u)
  exact (continuous_const.inner (H1.gradient Ω).continuous).sub
    (continuous_const.mul (continuous_const.inner (H1.value Ω).continuous))

instance {Ω : Opens Point} (s : ℝ) : CompleteSpace (dirichletEigenspace Ω s) :=
  (isClosed_weakEigenspace (Submodule.isClosed_topologicalClosure _) s).completeSpace_coe

instance {Ω : Opens Point} (s : ℝ) : CompleteSpace (neumannEigenspace Ω s) :=
  (isClosed_weakEigenspace (show IsClosed ((⊤ : Submodule ℂ (H1 Ω)) : Set (H1 Ω)) from isClosed_univ) s).completeSpace_coe

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

theorem analyticAt_clmApply_complex {x : X} {A : X → E →L[ℂ] F} {u : X → E}
    (hA : AnalyticAt ℝ A x) (hu : AnalyticAt ℝ u x) : AnalyticAt ℝ (fun y => A y (u y)) x := by
  let T := ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ
  let ev : E →L[ℝ] (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F
  have he : AnalyticAt ℝ (fun z : (E →L[ℝ] F) × E => z.1 z.2) (T (A x), u x) :=
    ev.flip.analyticAt_bilinear _
  exact he.comp₂ ((T.analyticAt _).comp hA) hu

theorem analyticAt_inner_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {x : X} {u v : X → E}
    (hu : AnalyticAt ℝ u x) (hv : AnalyticAt ℝ v x) : AnalyticAt ℝ (fun y => ⟪u y, v y⟫_ℂ) x := by
  let T := (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := E)).toContinuousLinearMap
  exact (T.analyticAt_bilinear (u x, v x)).comp₂ hu hv

variable {Ω : Opens Point} {x : X} {u v : X → H1 Ω}

theorem analyticAt_helmholtzForm {s : X → ℝ} (hs : AnalyticAt ℝ s x)
    (hu : AnalyticAt ℝ u x) (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun y => helmholtzForm Ω (s y) (u y) (v y)) x := by
  let J := (H1.value Ω).restrictScalars ℝ
  let G := (H1.gradient Ω).restrictScalars ℝ
  have he : AnalyticAt ℝ (fun y => energy Ω (u y) (v y)) x :=
    analyticAt_inner_real ((G.analyticAt _).comp hu) ((G.analyticAt _).comp hv)
  have hm : AnalyticAt ℝ (fun y => mass Ω (u y) (v y)) x :=
    analyticAt_inner_real ((J.analyticAt _).comp hu) ((J.analyticAt _).comp hv)
  simp only [helmholtzForm_apply]
  exact he.sub (((Complex.ofRealCLM.analyticAt _).comp hs).mul hm)

theorem analyticAt_boundaryCoordinateForm (i : Fin 2) (hu : AnalyticAt ℝ u x) (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun y => boundaryCoordinateForm Ω i (u y) (v y)) x := by
  let J := (H1.value Ω).restrictScalars ℝ
  let G := ((PiLp.proj 2 (fun _ : Fin 2 => L2 Ω) i).comp (H1.gradient Ω)).restrictScalars ℝ
  have h₁ := analyticAt_inner_real ((G.analyticAt _).comp hu) ((J.analyticAt _).comp hv)
  have h₂ := analyticAt_inner_real ((J.analyticAt _).comp hu) ((G.analyticAt _).comp hv)
  exact h₁.add h₂

end PlanarEigenvalueComparison
