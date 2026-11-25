module

public import PlanarEigenvalueComparison.ScaledFormInverse
public import PlanarEigenvalueComparison.AnalyticForms
import Mathlib.Tactic.LinearCombination

/-! # Prescribed Dirichlet data at a simple form-resolvent pole -/

public noncomputable section

set_option maxSynthPendingDepth 6
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000

open Filter TopologicalSpace
open scoped InnerProductSpace Topology

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

/-- The Riesz representative on the zero-trace space of testing a given lift. -/
def dirichletForcing (Ω : Opens Point) (s : ℝ) : H1 Ω →L[ℂ] H10 Ω :=
  (H10 Ω).orthogonalProjectionOnto.comp (shiftedGram (H1.value Ω) ((s : ℂ) + 1))

theorem inner_dirichletForcing (s : ℝ) (d : H10 Ω) (F : H1 Ω) :
    ⟪d, dirichletForcing Ω s F⟫_ℂ = helmholtzForm Ω s d F := by
  change ⟪d, (H10 Ω).orthogonalProjectionOnto (shiftedGram (H1.value Ω) ((s : ℂ) + 1) F)⟫_ℂ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, inner_shiftedGram]
  change ⟪(d : H1 Ω), F⟫_ℂ - ((s : ℂ) + 1) * mass Ω d F = _
  rw [H1.inner_eq_mass_add_energy, helmholtzForm_apply]
  ring

theorem analyticAt_dirichletForcing (Ω : Opens Point) (s : ℝ) :
    AnalyticAt ℝ (dirichletForcing Ω) s := by
  let P := ContinuousLinearMap.compL ℂ (H1 Ω) (H1 Ω) (H10 Ω) (H10 Ω).orthogonalProjectionOnto
  let c (t : ℝ) : ℂ := (t : ℂ) + 1
  have h : AnalyticAt ℂ (shiftedGram (H1.value Ω)) (c s) :=
    analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
  have hcast : AnalyticAt ℝ c s :=
    (Complex.ofRealCLM.analyticAt s).add analyticAt_const
  have hp : AnalyticAt ℝ (fun z => P (shiftedGram (H1.value Ω) z)) (c s) :=
    ((P.analyticAt _).comp h).restrictScalars
  exact AnalyticAt.comp (f := c) hp hcast

/-- A plane-wave or other Dirichlet lift, multiplied by the real spectral distance
from the fixed resonance. It is defined at the resonance as well. -/
def scaledDirichletLift (Ω : Opens Point) (s₀ s : ℝ) (F : H1 Ω) : H1 Ω :=
  ((s - s₀ : ℝ) : ℂ) • F -
    (scaledShiftedInverse (formInclusion (H10 Ω)) ((s₀ : ℂ) + 1) ((s : ℂ) + 1) (dirichletForcing Ω s F) : H1 Ω)

theorem scaledDirichletLift_trace (s₀ s : ℝ) (F : H1 Ω) :
    scaledDirichletLift Ω s₀ s F - ((s - s₀ : ℝ) : ℂ) • F ∈ H10 Ω := by
  let r := scaledShiftedInverse (formInclusion (H10 Ω)) ((s₀ : ℂ) + 1) ((s : ℂ) + 1) (dirichletForcing Ω s F)
  have he : scaledDirichletLift Ω s₀ s F - ((s - s₀ : ℝ) : ℂ) • F = -(r : H1 Ω) := by
    unfold scaledDirichletLift
    abel
  rw [he]
  exact Submodule.neg_mem _ r.property

set_option maxHeartbeats 2050000 in
theorem scaledDirichletLift_mem_solution {s₀ s : ℝ} (h₀ : 0 ≤ s₀)
    (hs : IsUnit (shiftedGram (reducedInclusion (formInclusion (H10 Ω)) ((s₀ : ℂ) + 1)) ((s : ℂ) + 1)))
    (F : H1 Ω) : scaledDirichletLift Ω s₀ s F ∈ helmholtzSolutions Ω s := by
  let c : ℂ := (s₀ : ℂ) + 1
  let z : ℂ := (s : ℂ) + 1
  let d : ℂ := ((s - s₀ : ℝ) : ℂ)
  let j := formInclusion (H10 Ω)
  let f := dirichletForcing Ω s F
  let r := scaledShiftedInverse j c z f
  have hc : c ≠ 0 := by
    change (s₀ : ℂ) + 1 ≠ 0
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    positivity
  have hd : z - c = d := by simp only [z, c, d, Complex.ofReal_sub]; ring
  have h := shiftedGram_scaledShiftedInverse j hc hs f
  rw [hd] at h
  intro v hv
  let v' : H10 Ω := ⟨v, hv⟩
  have hr : helmholtzForm Ω s v (r : H1 Ω) = d * helmholtzForm Ω s v F := by
    rw [← inner_shiftedGram_eq_helmholtz s v' r, show shiftedGram j z r = d • f from h, inner_smul_right,
      show ⟪v', f⟫_ℂ = _ from inner_dirichletForcing s v' F]
  change helmholtzForm Ω s v (d • F - (r : H1 Ω)) = 0
  rw [map_sub, map_smul, hr, smul_eq_mul, sub_self]

set_option maxHeartbeats 1650000 in
theorem analyticAt_scaledDirichletLift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s₀ : ℝ} {s : X → ℝ} {F : X → H1 Ω} {x : X} (hs : AnalyticAt ℝ s x) (hF : AnalyticAt ℝ F x)
    (h : IsUnit (shiftedGram (reducedInclusion (formInclusion (H10 Ω)) ((s₀ : ℂ) + 1)) ((s x : ℂ) + 1))) :
    AnalyticAt ℝ (fun y => scaledDirichletLift Ω s₀ (s y) (F y)) x := by
  let P := ((H10 Ω).subtypeL).restrictScalars ℝ
  let z (y : X) : ℂ := (s y : ℂ) + 1
  have hf := analyticAt_clmApply_complex ((analyticAt_dirichletForcing Ω (s x)).comp hs) hF
  have hz : AnalyticAt ℝ z x := ((Complex.ofRealCLM.analyticAt _).comp hs).add analyticAt_const
  have hS : AnalyticAt ℝ (scaledShiftedInverse (formInclusion (H10 Ω)) ((s₀ : ℂ) + 1)) (z x) :=
    (scaledShiftedInverse_analyticAt (formInclusion (H10 Ω)) h).restrictScalars
  have hr := analyticAt_clmApply_complex (AnalyticAt.comp (f := z) hS hz) hf
  have hδ : AnalyticAt ℝ (fun y => ((s y - s₀ : ℝ) : ℂ)) x :=
    (Complex.ofRealCLM.analyticAt _).comp (hs.sub analyticAt_const)
  exact (hδ.smul hF).sub ((P.analyticAt _).comp hr)

theorem scaledDirichletLift_at_resonance (s₀ : ℝ) (F : H1 Ω) :
    scaledDirichletLift Ω s₀ s₀ F =
      ((s₀ : ℂ) + 1) • ((resonantEigenspace (formInclusion (H10 Ω)) ((s₀ : ℂ) + 1)).starProjection
        (dirichletForcing Ω s₀ F) : H10 Ω) := by
  simp only [scaledDirichletLift, sub_self, Complex.ofReal_zero, zero_smul, scaledShiftedInverse_at_resonance,
    Submodule.coe_smul, neg_smul, zero_sub, Submodule.coe_neg, neg_neg]

theorem scaledDirichletLift_residue_mem (hc : IsCompactOperator (formInclusion (H10 Ω)))
    {s₀ : ℝ} (hs₀ : 0 ≤ s₀) (F : H1 Ω) : scaledDirichletLift Ω s₀ s₀ F ∈ dirichletEigenspace Ω s₀ := by
  have hc₀ : (s₀ : ℂ) + 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    positivity
  exact ⟨by simpa using scaledDirichletLift_trace s₀ s₀ F,
    scaledDirichletLift_mem_solution hs₀ (isUnit_reducedShiftedGram hc hc₀) F⟩

set_option maxHeartbeats 2100000 in
theorem mass_scaledDirichletLift_residue {s₀ : ℝ} (hs₀ : 0 ≤ s₀) {d : H1 Ω}
    (hd : d ∈ dirichletEigenspace Ω s₀) (F : H1 Ω) :
    mass Ω d (scaledDirichletLift Ω s₀ s₀ F) = helmholtzForm Ω s₀ d F := by
  let c : ℂ := (s₀ : ℂ) + 1
  let j := formInclusion (H10 Ω)
  let E := resonantEigenspace j c
  let d' : H10 Ω := ⟨d, hd.1⟩
  have hc : c ≠ 0 := by
    change (s₀ : ℂ) + 1 ≠ 0
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    positivity
  have hd₁ : d' ∈ E := by
    apply Module.End.mem_eigenspace_iff.mpr
    have hA : d' - c • gramOperator j d' = 0 := (mem_eigenspace_iff_shiftedGram_eq_zero s₀ d').mp hd
    have he := sub_eq_zero.mp hA
    have h := congrArg (fun u : H10 Ω => c⁻¹ • u) he
    change c⁻¹ • d' = c⁻¹ • (c • gramOperator j d') at h
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
    exact h.symm
  let F' := dirichletForcing Ω s₀ F
  let p := E.orthogonalProjectionOnto F'
  have hp : gramOperator j (p : H10 Ω) = c⁻¹ • (p : H10 Ω) := Module.End.mem_eigenspace_iff.mp p.property
  rw [scaledDirichletLift_at_resonance, map_smul, mass_apply, smul_eq_mul]
  change c * ⟪j d', j (p : H10 Ω)⟫_ℂ = helmholtzForm Ω s₀ d F
  rw [← inner_gramOperator, hp, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hc, one_mul,
    show ⟪d', (p : H10 Ω)⟫_ℂ = ⟪d', F'⟫_ℂ from E.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨d', hd₁⟩ F']
  exact inner_dirichletForcing s₀ d' F

end PlanarEigenvalueComparison
