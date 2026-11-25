module

public import PlanarEigenvalueComparison.Resolvent
public import PlanarEigenvalueComparison.Restriction
public import PlanarEigenvalueComparison.PlaneWaves
import Mathlib.Tactic.Ring

/-! # Prescribed plane-wave boundary data on a nonresonant ambient domain -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω M : Opens Point}

set_option maxHeartbeats 1300000 in
theorem helmholtzForm_dirichletFormResolvent (hc : IsCompactOperator (formInclusion (H10 M)))
    {s : ℝ} (hs : dirichletEigenspace M s = ⊥) (v : H10 M) (f : L2 M) :
    helmholtzForm M s v (dirichletFormResolvent M s f) = ⟪H10.value M v, f⟫_ℂ := by
  let j := formInclusion (H10 M)
  have hA : IsUnit (shiftedGram j ((s : ℂ) + 1)) := isUnit_shiftedGram_of_trivial_kernel hc _ fun u hu => by
    have h := (mem_eigenspace_iff_shiftedGram_eq_zero s u).mpr hu
    rw [show eigenspace (H10 M) s = ⊥ from hs] at h
    exact Subtype.ext ((Submodule.mem_bot ℂ).mp h)
  let r := dirichletFormResolvent M s f
  have hr : shiftedGram j ((s : ℂ) + 1) r = j.adjoint f := shiftedGram_gramResolvent_apply hA f
  calc
    _ = ⟪v, shiftedGram j ((s : ℂ) + 1) r⟫_ℂ := (inner_shiftedGram_eq_helmholtz s v r).symm
    _ = ⟪v, j.adjoint f⟫_ℂ := congrArg (fun z : H10 M => ⟪v, z⟫_ℂ) hr
    _ = _ := j.adjoint_inner_right v f

set_option maxHeartbeats 1400000 in
theorem helmholtzForm_extendH10_left (hΩM : Ω ≤ M) (s : ℝ) (v : H10 Ω) (u : H1 M) :
    helmholtzForm M s (extendH10 hΩM v : H1 M) u = helmholtzForm Ω s v (restrictH1 hΩM u) := by
  have hm : mass M (extendH10 hΩM v) u = mass Ω v (restrictH1 hΩM u) := by
    simp only [mass_apply, value_restrictH1]
    change ⟪H10.value M (extendH10 hΩM v), H1.value M u⟫_ℂ =
      ⟪H10.value Ω v, restrictL2 hΩM (H1.value M u)⟫_ℂ
    rw [value_extendH10]
    exact inner_extendL2_restrictL2 hΩM _ _
  have he : energy M (extendH10 hΩM v) u = energy Ω v (restrictH1 hΩM u) := by
    simp only [energy_apply, PiLp.inner_apply, gradient_extendH10, gradient_restrictH1]
    exact Finset.sum_congr rfl fun i _ => inner_extendL2_restrictL2 hΩM _ _
  change energy M (extendH10 hΩM v) u - (s : ℂ) * mass M (extendH10 hΩM v) u =
    energy Ω v (restrictH1 hΩM u) - (s : ℂ) * mass Ω v (restrictH1 hΩM u)
  exact congrArg₂ (fun a b : ℂ => a - (s : ℂ) * b) he hm

/-- The ambient Helmholtz solution with the plane wave as its Dirichlet trace. -/
def ambientPlaneSolution (hb : Bornology.IsBounded (M : Set Point)) (s : ℝ) (K : Point) : H1 M :=
  let e := planeWaveH1 hb K
  e - ((‖K‖ ^ 2 - s : ℝ) : ℂ) • (dirichletFormResolvent M s (H1.value M e) : H1 M)

theorem ambientPlaneSolution_sub_planeWaveH1 (hb : Bornology.IsBounded (M : Set Point)) (s : ℝ) (K : Point) :
    ambientPlaneSolution hb s K - planeWaveH1 hb K ∈ H10 M := by
  unfold ambientPlaneSolution
  rw [sub_right_comm, sub_self, zero_sub]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (dirichletFormResolvent M s _).property)

theorem ambientPlaneSolution_mem_helmholtzSolutions (hb : Bornology.IsBounded (M : Set Point))
    (hc : IsCompactOperator (formInclusion (H10 M))) {s : ℝ} (hs : dirichletEigenspace M s = ⊥) (K : Point) :
    ambientPlaneSolution hb s K ∈ helmholtzSolutions M s := by
  intro v hv
  unfold ambientPlaneSolution
  rw [map_sub, map_smul, smul_eq_mul, helmholtzForm_dirichlet_planeWaveH1 hb s K hv]
  have he := helmholtzForm_dirichletFormResolvent hc hs (⟨v, hv⟩ : H10 M) (H1.value M (planeWaveH1 hb K))
  change helmholtzForm M s v (dirichletFormResolvent M s (H1.value M (planeWaveH1 hb K))) =
    mass M v (planeWaveH1 hb K) at he
  rw [he, sub_self]

set_option maxHeartbeats 1400000 in
/-- The energy of two prescribed plane-wave boundary values is expressed
using the Dirichlet resolvent on the ambient volume. -/
theorem helmholtzForm_ambientPlaneSolution (hb : Bornology.IsBounded (M : Set Point))
    (hc : IsCompactOperator (formInclusion (H10 M))) {s : ℝ} (hs : dirichletEigenspace M s = ⊥) (K L : Point) :
    helmholtzForm M s (ambientPlaneSolution hb s K) (ambientPlaneSolution hb s L) =
      ((⟪K, L⟫_ℝ - s : ℝ) : ℂ) * mass M (planeWaveH1 hb K) (planeWaveH1 hb L) -
      (((‖K‖ ^ 2 - s) * (‖L‖ ^ 2 - s) : ℝ) : ℂ) *
        ⟪H1.value M (planeWaveH1 hb K), dirichletResolventOnValues M s (H1.value M (planeWaveH1 hb L))⟫_ℂ := by
  let u := ambientPlaneSolution hb s K
  let v := ambientPlaneSolution hb s L
  let e := planeWaveH1 hb K
  let f := planeWaveH1 hb L
  let r := dirichletFormResolvent M s (H1.value M f)
  let q := helmholtzForm M s
  have hV := ambientPlaneSolution_mem_helmholtzSolutions hb hc hs L
  have hdiff := ambientPlaneSolution_sub_planeWaveH1 hb s K
  have hcut : q u v = q e v := by
    have hz : q (u - e) v = 0 := hV _ hdiff
    rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at hz
  have hQr := helmholtzForm_dirichlet_planeWaveH1 hb s K r.property
  have hRc : q e r = ((‖K‖ ^ 2 - s : ℝ) : ℂ) * ⟪H1.value M e, dirichletResolventOnValues M s (H1.value M f)⟫_ℂ := by
    have h := congrArg (starRingEnd ℂ) hQr
    rw [(helmholtzForm_isSymm M s).eq, map_mul, Complex.conj_ofReal, mass_apply, inner_conj_symm] at h
    exact h
  change q u v = _
  rw [hcut]
  change q e (f - ((‖L‖ ^ 2 - s : ℝ) : ℂ) • (r : H1 M)) = _
  rw [map_sub, map_smul, smul_eq_mul, hRc, helmholtzForm_planeWaveH1, Complex.ofReal_mul]
  ring

end PlanarEigenvalueComparison
