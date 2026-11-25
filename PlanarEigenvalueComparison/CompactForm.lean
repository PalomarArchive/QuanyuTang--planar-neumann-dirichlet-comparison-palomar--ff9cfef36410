module

public import PlanarEigenvalueComparison.Laplacian
public import PlanarEigenvalueComparison.Rellich
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compact operators associated with the weak forms

The Gram operator of a compact inclusion `j : V → L²` is `j† j` on the
form domain. The Helmholtz pairing at `s` corresponds to `1 - (s + 1) j† j`.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

section Gram

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Riesz representative of the mass form for an inclusion `j`. -/
def gramOperator (j : V →L[ℂ] H) : V →L[ℂ] V := j.adjoint.comp j

theorem inner_gramOperator {j : V →L[ℂ] H} (v u : V) :
    ⟪v, gramOperator j u⟫_ℂ = ⟪j v, j u⟫_ℂ := j.adjoint_inner_right v (j u)

theorem gramOperator_isSymmetric (j : V →L[ℂ] H) : (gramOperator j).IsSymmetric := by
  intro v u
  change ⟪j.adjoint (j v), u⟫_ℂ = ⟪v, j.adjoint (j u)⟫_ℂ
  rw [j.adjoint_inner_left, j.adjoint_inner_right]

theorem gramOperator_isCompact {j : V →L[ℂ] H} (hj : IsCompactOperator j) :
    IsCompactOperator (gramOperator j) := hj.clm_comp j.adjoint

theorem gramOperator_strictly_positive {j : V →L[ℂ] H} (hj : Function.Injective j) {u : V}
    (hu : u ≠ 0) : 0 < (⟪u, gramOperator j u⟫_ℂ).re := by
  have hju : j u ≠ 0 := fun h => hu (hj (by simpa using h))
  rw [inner_gramOperator, inner_self_eq_norm_sq_to_K]
  change 0 < (((‖j u‖ : ℝ) : ℂ) ^ 2).re
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  exact pow_pos (norm_pos_iff.mpr hju) 2

theorem gramOperator_injective {j : V →L[ℂ] H} (hj : Function.Injective j) :
    Function.Injective (gramOperator j) := by
  change Function.Injective (gramOperator j).toLinearMap
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  by_contra h
  have hpositive := gramOperator_strictly_positive hj h
  rw [show gramOperator j u = 0 from LinearMap.mem_ker.mp hu, inner_zero_right] at hpositive
  simp at hpositive

/-- The bounded operator on the form domain representing the shifted energy. -/
def shiftedGram (j : V →L[ℂ] H) (c : ℂ) : V →L[ℂ] V := 1 - c • gramOperator j

/-- The identity minus a compact operator is invertible if its kernel vanishes. -/
theorem isUnit_one_sub_compact_of_trivial_kernel {T : V →L[ℂ] V} (hT : IsCompactOperator T)
    (hker : ∀ u, (1 - T) u = 0 → u = 0) : IsUnit (1 - T) := by
  have hspec : (1 : ℂ) ∉ spectrum ℂ T := by
    intro h
    obtain ⟨u, hu, hu₀⟩ := ((hT.hasEigenvalue_iff_mem_spectrum one_ne_zero).mpr h).exists_hasEigenvector
    have hTu : T u = u := by simpa using (Module.End.mem_eigenspace_iff.mp hu)
    apply hu₀ (hker u ?_)
    change u - T u = 0
    rw [hTu, sub_self]
  simpa only [map_one] using (spectrum.notMem_iff.mp hspec)

theorem inner_shiftedGram (j : V →L[ℂ] H) (c : ℂ) (v u : V) :
    ⟪v, shiftedGram j c u⟫_ℂ = ⟪v, u⟫_ℂ - c * ⟪j v, j u⟫_ℂ := by
  simp [shiftedGram, inner_sub_right, inner_smul_right, inner_gramOperator]

theorem gramOperator_apply_of_shiftedGram_eq_zero {j : V →L[ℂ] H} {c : ℂ} (hc : c ≠ 0)
    {u : V} (hu : shiftedGram j c u = 0) : gramOperator j u = c⁻¹ • u := by
  have hshift : u - c • gramOperator j u = 0 := hu
  have h := congrArg (fun w : V => c⁻¹ • w) (sub_eq_zero.mp hshift)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
  exact h.symm

/-- The Fredholm alternative makes an injective shift of the compact
Gram operator invertible on the Hilbert form domain. -/
theorem isUnit_shiftedGram_of_trivial_kernel {j : V →L[ℂ] H} (hj : IsCompactOperator j) (c : ℂ)
    (hker : ∀ u, shiftedGram j c u = 0 → u = 0) : IsUnit (shiftedGram j c) := by
  by_cases hc : c = 0
  · simp [hc, shiftedGram]
  have hspec : c⁻¹ ∉ spectrum ℂ (gramOperator j) := by
    intro h
    have heig := ((gramOperator_isCompact hj).hasEigenvalue_iff_mem_spectrum (inv_ne_zero hc)).mpr h
    obtain ⟨u, hu, hu₀⟩ := heig.exists_hasEigenvector
    have htu : gramOperator j u = c⁻¹ • u := Module.End.mem_eigenspace_iff.mp hu
    have hzero : shiftedGram j c u = 0 := by
      simp [shiftedGram, htu, smul_smul, mul_inv_cancel₀ hc]
    exact hu₀ (hker u hzero)
  have hunit := spectrum.notMem_iff.mp hspec
  have hcunit : IsUnit (algebraMap ℂ (V →L[ℂ] V) c) :=
    (isUnit_iff_ne_zero.mpr hc).map (algebraMap ℂ (V →L[ℂ] V))
  convert hcunit.mul hunit using 1
  rw [mul_sub, ← map_mul, mul_inv_cancel₀ hc, map_one, ← Algebra.smul_def, shiftedGram]

private theorem exists_shiftedGram_solution {j : V →L[ℂ] H} {c : ℂ}
    (h : IsUnit (shiftedGram j c)) : ∃ R : H →L[ℂ] V, ∀ f,
      shiftedGram j c (R f) = j.adjoint f := by
  obtain ⟨A, hA⟩ := h
  let R : H →L[ℂ] V := ((↑A⁻¹ : V →L[ℂ] V)).comp j.adjoint
  refine ⟨R, fun f => ?_⟩
  rw [← hA]
  exact DFunLike.congr_fun (Units.mul_inv A) (j.adjoint f)

end Gram

/-- The inclusion of a Sobolev form domain into `L²(Ω)`. -/
def formInclusion {Ω : Opens Point} (V : Submodule ℂ (H1 Ω)) : V →L[ℂ] L2 Ω :=
  (H1.value Ω).domRestrict V

theorem formInclusion_injective {Ω : Opens Point} (V : Submodule ℂ (H1 Ω)) :
    Function.Injective (formInclusion V) := (H1.value_injective Ω).comp Subtype.coe_injective

theorem formInclusion_isCompact {Ω : Opens Point} (V : Submodule ℂ (H1 Ω))
    (hb : Bornology.IsBounded (Ω : Set Point)) (hLip : HasLipschitzBoundary (Ω : Set Point)) :
    IsCompactOperator (formInclusion V) := (H1.isCompactOperator_value Ω hb hLip).comp_clm V.subtypeL

set_option maxHeartbeats 720000 in
theorem inner_shiftedGram_eq_helmholtz {Ω : Opens Point} {V : Submodule ℂ (H1 Ω)} [CompleteSpace V]
    (s : ℝ) (v u : V) :
    ⟪v, shiftedGram (formInclusion V) ((s : ℂ) + 1) u⟫_ℂ = helmholtzForm Ω s v u := by
  rw [inner_shiftedGram]
  change ⟪(v : H1 Ω), (u : H1 Ω)⟫_ℂ - ((s : ℂ) + 1) * mass Ω v u =
    energy Ω v u - (s : ℂ) * mass Ω v u
  rw [H1.inner_eq_mass_add_energy]
  ring

/-- A weak Laplace eigenspace is the kernel of the shifted Gram operator
on its form domain. -/
theorem mem_eigenspace_iff_shiftedGram_eq_zero {Ω : Opens Point} {V : Submodule ℂ (H1 Ω)}
    [CompleteSpace V] (s : ℝ) (u : V) : (u : H1 Ω) ∈ eigenspace V s ↔
      shiftedGram (formInclusion V) ((s : ℂ) + 1) u = 0 := by
  change ((u : H1 Ω) ∈ V ∧ ∀ v ∈ V, helmholtzForm Ω s v u = 0) ↔ _
  constructor
  · rintro ⟨_, h⟩
    apply ext_inner_left ℂ
    intro v
    rw [inner_shiftedGram_eq_helmholtz, inner_zero_right]
    exact h v v.property
  · intro h
    refine ⟨u.property, fun v hv => ?_⟩
    rw [← inner_shiftedGram_eq_helmholtz s (⟨v, hv⟩ : V) u, h, inner_zero_right]

set_option maxHeartbeats 1000000 in
/-- Away from the weak spectrum the shifted equation has a bounded solution
operator from `L²` to the form domain. -/
theorem exists_formResolvent {Ω : Opens Point} {V : Submodule ℂ (H1 Ω)} [CompleteSpace V]
    (hcompact : IsCompactOperator (formInclusion V)) (s : ℝ) (hs : eigenspace V s = ⊥) :
    ∃ R : L2 Ω →L[ℂ] V, ∀ (f : L2 Ω) (v : V),
      helmholtzForm Ω s v (R f) = ⟪formInclusion V v, f⟫_ℂ := by
  let j := formInclusion V
  have hker (u : V) (hu : shiftedGram j ((s : ℂ) + 1) u = 0) : u = 0 := by
    have he := (mem_eigenspace_iff_shiftedGram_eq_zero s u).mpr hu
    exact Subtype.ext (by simpa [hs] using he)
  have hunit : IsUnit (shiftedGram j ((s : ℂ) + 1)) :=
    isUnit_shiftedGram_of_trivial_kernel hcompact ((s : ℂ) + 1) hker
  obtain ⟨R, hR⟩ := exists_shiftedGram_solution hunit
  refine ⟨R, fun f v => ?_⟩
  calc
    _ = ⟪v, shiftedGram j ((s : ℂ) + 1) (R f)⟫_ℂ :=
      (inner_shiftedGram_eq_helmholtz s v (R f)).symm
    _ = ⟪j v, f⟫_ℂ := by rw [hR, j.adjoint_inner_right]

set_option maxHeartbeats 1500000 in
/-- Each weak eigenspace has finite complex multiplicity for a compact form inclusion. -/
theorem finite_weakEigenspace {Ω : Opens Point} {V : Submodule ℂ (H1 Ω)} [CompleteSpace V]
    (hc : IsCompactOperator (formInclusion V)) (s : ℝ) : Module.Finite ℂ (eigenspace V s) := by
  by_cases hs : s < 0
  · rw [eigenspace_eq_bot_of_neg V hs]
    infer_instance
  let c : ℂ := (s : ℂ) + 1
  have hc₀ : c ≠ 0 := by
    have h : s + 1 ≠ 0 := by linarith
    simpa only [c, Complex.ofReal_add, Complex.ofReal_one] using Complex.ofReal_ne_zero.mpr h
  let T := gramOperator (formInclusion V)
  let E := Module.End.eigenspace T.toLinearMap c⁻¹
  have hT : IsCompactOperator T := gramOperator_isCompact hc
  let _ : Module.Finite ℂ E := ContinuousLinearMap.finite_dimensional_eigenspace hT _ (inv_ne_zero hc₀)
  let J : eigenspace V s →ₗ[ℂ] V := Submodule.inclusion fun _ hx => hx.1
  have hJ (u : eigenspace V s) : J u ∈ E := by
    have hu : (J u : H1 Ω) ∈ eigenspace V s := u.property
    have he : shiftedGram (formInclusion V) c (J u) = 0 :=
      (mem_eigenspace_iff_shiftedGram_eq_zero s (J u)).mp hu
    exact Module.End.mem_eigenspace_iff.mpr (gramOperator_apply_of_shiftedGram_eq_zero hc₀ he)
  have hinj : Function.Injective J := fun x y h =>
    Subtype.ext (congrArg (fun u : V => (u : H1 Ω)) h)
  exact Module.Finite.of_injective (J.codRestrict E hJ) fun x y h => hinj (congrArg Subtype.val h)

end PlanarEigenvalueComparison
