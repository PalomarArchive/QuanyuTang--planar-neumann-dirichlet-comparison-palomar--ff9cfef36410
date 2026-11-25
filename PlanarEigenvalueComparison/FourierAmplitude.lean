module

public import PlanarEigenvalueComparison.NegativeAmplitudes
public import PlanarEigenvalueComparison.Resolvent
public import PlanarEigenvalueComparison.SpectralIndex
public import PlanarEigenvalueComparison.WeightedFourier
import Mathlib.Tactic.Linarith

/-! # Negative Fourier amplitudes from the Dirichlet spectrum -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

/-- The amplitude form associated with the weighted Fourier restriction and
the weak Dirichlet resolvent. -/
def fourierAmplitudeForm (hb : Bornology.IsBounded (Ω : Set Point)) (s : ℝ) : SesqForm (L2 (lowFrequencies s)) :=
  let T := (weightedFourierRestriction hb s).adjoint
  innerₛₗ ℂ + ((innerₛₗ ℂ).comp T.toLinearMap).compl₂ ((dirichletResolventOnValues Ω s).comp T).toLinearMap

theorem fourierAmplitudeForm_diag (hb : Bornology.IsBounded (Ω : Set Point)) (s : ℝ)
    (a : L2 (lowFrequencies s)) :
    fourierAmplitudeForm hb s a a =
      ⟪a, a⟫_ℂ + ⟪(weightedFourierRestriction hb s).adjoint a,
        dirichletResolventOnValues Ω s ((weightedFourierRestriction hb s).adjoint a)⟫_ℂ := rfl

private theorem shiftedForm_isSymmetric (s : ℝ) :
    (shiftedGram (formInclusion (H10 Ω)) ((s : ℂ) + 1)).IsSymmetric := by
  let A := shiftedGram (formInclusion (H10 Ω)) ((s : ℂ) + 1)
  intro u v
  change ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ
  calc
    _ = (starRingEnd ℂ) ⟪v, A u⟫_ℂ := (inner_conj_symm (A u) v).symm
    _ = (starRingEnd ℂ) (helmholtzForm Ω s v u) := congrArg (starRingEnd ℂ) (inner_shiftedGram_eq_helmholtz s v u)
    _ = helmholtzForm Ω s u v := (helmholtzForm_isSymm Ω s).eq v u
    _ = _ := (inner_shiftedGram_eq_helmholtz s u v).symm

set_option maxHeartbeats 1000000 in
private theorem amplitude_diag_with_form_operator (hb : Bornology.IsBounded (Ω : Set Point)) (s : ℝ)
    (f : L2 (lowFrequencies s)) :
    let j := formInclusion (H10 Ω)
    let B := weightedFourierRestriction hb s
    let S := (B.comp j).adjoint
    let A := shiftedGram j ((s : ℂ) + 1)
    fourierAmplitudeForm hb s f f = ⟪f, f⟫_ℂ + ⟪S f, (Ring.inverse A) (S f)⟫_ℂ := by
  dsimp only
  let j := formInclusion (H10 Ω)
  let B := weightedFourierRestriction hb s
  let S := (B.comp j).adjoint
  let A := shiftedGram j ((s : ℂ) + 1)
  let u := B.adjoint f
  change fourierAmplitudeForm hb s f f = ⟪f, f⟫_ℂ + ⟪S f, (Ring.inverse A) (S f)⟫_ℂ
  have hS : S f = j.adjoint u := DFunLike.congr_fun (ContinuousLinearMap.adjoint_comp B j) f
  have hp : ⟪u, dirichletResolventOnValues Ω s u⟫_ℂ = ⟪j.adjoint u, (Ring.inverse A) (j.adjoint u)⟫_ℂ :=
    (j.adjoint_inner_left ((Ring.inverse A) (j.adjoint u)) u).symm
  calc
    _ = ⟪f, f⟫_ℂ + ⟪u, dirichletResolventOnValues Ω s u⟫_ℂ := fourierAmplitudeForm_diag hb s f
    _ = ⟪f, f⟫_ℂ + ⟪j.adjoint u, (Ring.inverse A) (j.adjoint u)⟫_ℂ := congrArg (⟪f, f⟫_ℂ + ·) hp
    _ = _ := congrArg (fun w : H10 Ω => ⟪f, f⟫_ℂ + ⟪w, (Ring.inverse A) w⟫_ℂ) hS.symm

set_option maxHeartbeats 4800000 in
/-- At a nonresonant energy, every negative Dirichlet direction
on the domain supplies a negative direction for the Fourier amplitude form. -/
theorem exists_negativeFourierAmplitudeSpace (hb : Bornology.IsBounded (Ω : Set Point))
    (hLip : HasLipschitzBoundary (Ω : Set Point)) {s : ℝ}
    (hregular : dirichletEigenspace Ω s = ⊥) :
    ∃ E : Submodule ℂ (L2 (lowFrequencies s)), Module.Finite ℂ E ∧
      NegativeOn (fourierAmplitudeForm hb s) E ∧
      Module.finrank ℂ E = Module.finrank ℂ (eigenvalueSubspaceLT (H10 Ω) s) := by
  let V := H10 Ω
  let j := formInclusion V
  let c := (s : ℂ) + 1
  let A := shiftedGram j c
  let B := weightedFourierRestriction hb s
  let C := B.comp j
  let S := C.adjoint
  let G := A + gramOperator C
  have hc : IsCompactOperator j := H10.isCompactOperator_value Ω hb hLip
  have hcompC : IsCompactOperator C := hc.clm_comp B
  have hA : IsUnit A := isUnit_shiftedGram_of_trivial_kernel hc c fun u hu => by
    have h : (u : H1 Ω) ∈ dirichletEigenspace Ω s := (mem_eigenspace_iff_shiftedGram_eq_zero s u).mpr hu
    rw [hregular] at h
    exact Subtype.ext ((Submodule.mem_bot ℂ).mp h)
  have hGpos (u : V) (hu : u ≠ 0) : 0 < (⟪u, G u⟫_ℂ).re := by
    have hu' : (u : H1 Ω) ≠ 0 := fun h => hu (Subtype.ext h)
    have h := helmholtzForm_diag_add_lowFrequency_mass_pos hb u.property hu' s
    have hinnerC := inner_gramOperator (j := C) u u
    have hinnerA := inner_shiftedGram_eq_helmholtz s u u
    change 0 < (⟪u, A u + gramOperator C u⟫_ℂ).re
    rw [inner_add_right, Complex.add_re, hinnerA, hinnerC]
    change 0 < (helmholtzForm Ω s u u).re + (⟪B (H1.value Ω u), B (H1.value Ω u)⟫_ℂ).re
    rw [inner_self_eq_norm_sq_to_K]
    have hr : ((((‖B (H1.value Ω u)‖ : ℝ) : ℂ) ^ 2).re) = ‖B (H1.value Ω u)‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    change 0 < (helmholtzForm Ω s u u).re + (((‖B (H1.value Ω u)‖ : ℝ) : ℂ) ^ 2).re
    rwa [hr, norm_sq_weightedFourierRestriction hb s]
  have hGnonneg (u : V) : 0 ≤ (⟪u, G u⟫_ℂ).re := by
    by_cases hu : u = 0
    · simp [hu]
    · exact (hGpos u hu).le
  have hGsymm : G.IsSymmetric := (shiftedForm_isSymmetric (Ω := Ω) s).add (gramOperator_isSymmetric C)
  have hBid : G = A + S.comp S.adjoint := by
    have hAdj : S.adjoint = C := ContinuousLinearMap.adjoint_adjoint C
    exact congrArg (fun T : V →L[ℂ] L2 (lowFrequencies s) => A + S.comp T) hAdj.symm
  have hGin : IsUnit G := by
    let K := c • gramOperator j - gramOperator C
    have hK : IsCompactOperator K := ((gramOperator_isCompact hc).smul c).sub (gramOperator_isCompact hcompC)
    have hEq : G = 1 - K := by
      change (1 - c • gramOperator j) + gramOperator C = 1 - (c • gramOperator j - gramOperator C)
      abel
    rw [hEq]
    exact isUnit_one_sub_compact_of_trivial_kernel hK fun u hu => by
      by_contra hn
      have hp := hGpos u hn
      rw [hEq, hu, inner_zero_right] at hp
      simp at hp
  obtain ⟨a, ha⟩ := hA
  obtain ⟨g, hg⟩ := hGin
  have hG' : (g : V →L[ℂ] V) = (a : V →L[ℂ] V) + S.comp S.adjoint :=
    hg.trans (hBid.trans (congrArg (fun T : V →L[ℂ] V => T + S.comp S.adjoint) ha.symm))
  have hGsymm' : (g : V →L[ℂ] V).IsSymmetric := hg.symm ▸ hGsymm
  have hng (u : V) : 0 ≤ (⟪u, (g : V →L[ℂ] V) u⟫_ℂ).re :=
    (congrArg (fun T : V →L[ℂ] V => (⟪u, T u⟫_ℂ).re) hg).symm ▸ hGnonneg u
  obtain ⟨F, hF⟩ := exists_negativeAmplitudeMap a g S hG' hGsymm' hng
  have hInv : Ring.inverse A = (↑a⁻¹ : V →L[ℂ] V) :=
    (congrArg Ring.inverse ha).symm.trans (Ring.inverse_unit a)
  have hJ (f : L2 (lowFrequencies s)) : fourierAmplitudeForm hb s f f =
      ⟪f, f⟫_ℂ + ⟪S f, (↑a⁻¹ : V →L[ℂ] V) (S f)⟫_ℂ := by
    exact (amplitude_diag_with_form_operator hb s f).trans
      (congrArg (fun T : V →L[ℂ] V => ⟪f, f⟫_ℂ + ⟪S f, T (S f)⟫_ℂ) hInv)
  let L := lowerSpectralSpace V s
  let _ : Module.Finite ℂ L := finite_lowerSpectralSpace hc s
  have hneg (u : V) (hu : u ∈ L) (hu₀ : u ≠ 0) : (fourierAmplitudeForm hb s (F u) (F u)).re < 0 := by
    rw [hJ]
    apply hF u
    have hpair : ⟪(a : V →L[ℂ] V) u, u⟫_ℂ = helmholtzForm Ω s (u : H1 Ω) (u : H1 Ω) :=
      (congrArg (fun T : V →L[ℂ] V => ⟪T u, u⟫_ℂ) ha).trans
        (((shiftedForm_isSymmetric (Ω := Ω) s) u u).trans (inner_shiftedGram_eq_helmholtz s u u))
    exact (congrArg Complex.re hpair).symm ▸ negativeOn_lowerSpectralSpace V s u hu hu₀
  let P : L →ₗ[ℂ] L2 (lowFrequencies s) := F.toLinearMap.comp L.subtype
  have hP : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    by_contra h
    have hn := hneg (u : V) u.property (fun hz => h (Subtype.ext hz))
    have hzero : F (u : V) = 0 := LinearMap.mem_ker.mp hu
    simpa only [hzero, map_zero, LinearMap.zero_apply, Complex.zero_re, lt_irrefl] using hn
  have hdim : Module.finrank ℂ L = Module.finrank ℂ (eigenvalueSubspaceLT V s) := by
    have he := (Submodule.equivMapOfInjective V.subtype Subtype.coe_injective L).finrank_eq
    rw [lowerSpectralSpace_map_subtype] at he
    exact he
  refine ⟨P.range, inferInstance, ?_, (LinearEquiv.ofInjective P hP).finrank_eq.symm.trans hdim⟩
  rintro _ ⟨u, rfl⟩ hn
  apply hneg (u : V) u.property
  intro hz
  apply hn
  change F (u : V) = 0
  rw [hz, map_zero]

end PlanarEigenvalueComparison
