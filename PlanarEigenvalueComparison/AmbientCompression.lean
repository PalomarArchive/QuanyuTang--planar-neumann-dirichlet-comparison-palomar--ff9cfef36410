module

public import PlanarEigenvalueComparison.ResonantIndex
public import PlanarEigenvalueComparison.ZeroExtension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The ambient Dirichlet index bound for functions orthogonal to the domain -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω M : Opens Point}

set_option maxHeartbeats 1350000 in
private theorem mass_extendH10 (hΩ : Ω ≤ M) (u v : H10 Ω) :
    mass M (extendH10 hΩ u : H1 M) (extendH10 hΩ v : H1 M) = mass Ω u v := by
  change ⟪H10.value M (extendH10 hΩ u), H10.value M (extendH10 hΩ v)⟫_ℂ =
    ⟪H10.value Ω u, H10.value Ω v⟫_ℂ
  calc
    _ = ⟪extendL2 hΩ (H10.value Ω u), extendL2 hΩ (H10.value Ω v)⟫_ℂ :=
      congrArg₂ (fun a b : L2 M => ⟪a, b⟫_ℂ) (value_extendH10 hΩ u) (value_extendH10 hΩ v)
    _ = _ := (extendL2 hΩ).inner_map_map (H10.value Ω u) (H10.value Ω v)

set_option maxHeartbeats 1700000 in
private theorem energy_extendH10 (hΩ : Ω ≤ M) (u v : H10 Ω) :
    energy M (extendH10 hΩ u : H1 M) (extendH10 hΩ v : H1 M) = energy Ω u v := by
  let a := H1.gradient M (extendH10 hΩ u : H1 M)
  let b := H1.gradient M (extendH10 hΩ v : H1 M)
  let a' := H1.gradient Ω (u : H1 Ω)
  let b' := H1.gradient Ω (v : H1 Ω)
  have hpair (i : Fin 2) : ⟪a i, b i⟫_ℂ = ⟪a' i, b' i⟫_ℂ := by
    calc
      _ = ⟪extendL2 hΩ (a' i), extendL2 hΩ (b' i)⟫_ℂ :=
        congrArg₂ (fun x y : L2 M => ⟪x, y⟫_ℂ) (gradient_extendH10 hΩ u i) (gradient_extendH10 hΩ v i)
      _ = _ := (extendL2 hΩ).inner_map_map (a' i) (b' i)
  change ⟪a, b⟫_ℂ = ⟪a', b'⟫_ℂ
  calc
    _ = ∑ i, ⟪a i, b i⟫_ℂ := PiLp.inner_apply a b
    _ = ∑ i, ⟪a' i, b' i⟫_ℂ := Finset.sum_congr rfl fun i _ => hpair i
    _ = _ := (PiLp.inner_apply a' b').symm

set_option maxHeartbeats 1400000 in
theorem helmholtzForm_extendH10 (hΩ : Ω ≤ M) (s : ℝ) (u v : H10 Ω) :
    helmholtzForm M s (extendH10 hΩ u : H1 M) (extendH10 hΩ v : H1 M) =
      helmholtzForm Ω s u v := by
  change energy M (extendH10 hΩ u) (extendH10 hΩ v) - (s : ℂ) * mass M (extendH10 hΩ u) (extendH10 hΩ v) =
    energy Ω u v - (s : ℂ) * mass Ω u v
  exact congrArg₂ (fun a b : ℂ => a - (s : ℂ) * b) (energy_extendH10 hΩ u v) (mass_extendH10 hΩ u v)

set_option maxHeartbeats 1200000 in
theorem extendH10_injective (hΩ : Ω ≤ M) : Function.Injective (extendH10 hΩ) := by
  intro u v huv
  have h := congrArg (H10.value M) huv
  have hj := (value_extendH10 hΩ u).symm.trans (h.trans (value_extendH10 hΩ v))
  exact Subtype.ext ((H1.value_injective Ω) ((extendL2 hΩ).injective hj))

private theorem ambient_index_bound {V : Type*} [AddCommGroup V] [Module ℂ V]
    {q : SesqForm V} (hq : q.IsSymm) (hR : radical q = ⊥) {n : ℕ} (hn : HasNegativeIndex q ⊤ n)
    {D E B : Submodule ℂ V} [Module.Finite ℂ D] [Module.Finite ℂ E]
    (hD : D ≤ B) (hE : E ≤ B) (hDE : E ≤ D.orthogonalBilin q)
    (hiso : ∀ x ∈ D, ∀ y ∈ D, q x y = 0) (hneg : NegativeOn q E) :
    NegativeIndexAtMost q (B.orthogonalBilin q) (n - (Module.finrank ℂ E + Module.finrank ℂ D)) := by
  have hdis : Disjoint D (radical q) := by rw [hR]; exact disjoint_bot_right
  obtain ⟨hbound, _⟩ := hasNegativeIndex_orthogonal_of_isotropic hq hdis hiso hn
  intro F hF hf hfneg
  let _ := hf
  have hDF : F ≤ D.orthogonalBilin q := hF.trans (Submodule.orthogonalBilin_le (B := q) hD)
  have hEF : F ≤ E.orthogonalBilin q := hF.trans (Submodule.orthogonalBilin_le (B := q) hE)
  have hlo := hbound.1 (E ⊔ F) (sup_le hDE hDF) inferInstance (hneg.sup_of_orthogonal hq hfneg hEF)
  have hdisjoint := hneg.disjoint_orthogonal.mono_right hEF
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq E F
  rw [hdisjoint.eq_bot, finrank_bot, add_zero] at hdim
  omega

theorem radical_pullback_dirichletForm {s : ℝ} (hreg : dirichletEigenspace M s = ⊥) :
    radical (pullbackForm (helmholtzForm M s) (H10 M).subtype) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  have h : (u : H1 M) ∈ dirichletEigenspace M s := ⟨u.property, fun v hv => mem_radical.mp hu ⟨v, hv⟩⟩
  rw [hreg] at h
  exact Subtype.ext ((Submodule.mem_bot ℂ).mp h)

set_option maxHeartbeats 3200000 in
/-- Orthogonality to zero extensions of the Dirichlet form domain removes
its inclusive Dirichlet count from the ambient negative index. -/
theorem negativeIndexAtMost_orthogonal_extendH10 (hΩM : Ω ≤ M)
    (hcΩ : IsCompactOperator (formInclusion (H10 Ω))) (hcM : IsCompactOperator (formInclusion (H10 M)))
    {s : ℝ} (hreg : dirichletEigenspace M s = ⊥) :
    NegativeIndexAtMost (pullbackForm (helmholtzForm M s) (H10 M).subtype)
      ((extendH10 hΩM).range.orthogonalBilin (pullbackForm (helmholtzForm M s) (H10 M).subtype))
      (dirichletCountLT M s - dirichletCountLE Ω s) := by
  let q := pullbackForm (helmholtzForm M s) (H10 M).subtype
  let J := extendH10 hΩM
  let B := J.range
  let L := lowerSpectralSpace (H10 Ω) s
  let Z := (dirichletEigenspace Ω s).comap (H10 Ω).subtype
  let D := Z.map J
  let E := L.map J
  have hq : q.IsSymm := ⟨fun u v => (helmholtzForm_isSymm M s).eq (u : H1 M) (v : H1 M)⟩
  have hR : radical q = ⊥ := radical_pullback_dirichletForm hreg
  have hZ : Z.map (H10 Ω).subtype = dirichletEigenspace Ω s := by
    apply Submodule.map_comap_eq_self
    rw [Submodule.range_subtype]
    exact inf_le_left
  let eZ : Z ≃ₗ[ℂ] dirichletEigenspace Ω s := by
    rw [← hZ]
    exact Submodule.equivMapOfInjective (H10 Ω).subtype Subtype.coe_injective Z
  let eL : L ≃ₗ[ℂ] eigenvalueSubspaceLT (H10 Ω) s := by
    rw [← lowerSpectralSpace_map_subtype]
    exact Submodule.equivMapOfInjective (H10 Ω).subtype Subtype.coe_injective L
  let eD : Z ≃ₗ[ℂ] D := Submodule.equivMapOfInjective J (extendH10_injective hΩM) Z
  let eE : L ≃ₗ[ℂ] E := Submodule.equivMapOfInjective J (extendH10_injective hΩM) L
  let _ : Module.Finite ℂ (dirichletEigenspace Ω s) := finite_weakEigenspace hcΩ s
  let _ : Module.Finite ℂ Z := Module.Finite.of_injective eZ.toLinearMap eZ.injective
  let _ : Module.Finite ℂ L := finite_lowerSpectralSpace hcΩ s
  have hbD : D ≤ B := by rintro _ ⟨v, _, rfl⟩; exact LinearMap.mem_range_self J v
  have hbE : E ≤ B := by rintro _ ⟨v, _, rfl⟩; exact LinearMap.mem_range_self J v
  have heq (u v : H10 Ω) : q (J u) (J v) = helmholtzForm Ω s u v := helmholtzForm_extendH10 hΩM s u v
  have hDzero (d : H10 Ω) (hd : d ∈ Z) (x : H10 Ω) : q (J d) (J x) = 0 := by
    rw [heq]
    have h : (d : H1 Ω) ∈ dirichletEigenspace Ω s := hd
    exact (helmholtzForm_isSymm Ω s).eq_iff.mp (h.2 x x.property)
  have hDE : E ≤ D.orthogonalBilin q := by
    rintro _ ⟨x, _, rfl⟩ _ ⟨d, hd, rfl⟩
    exact hDzero d hd x
  have hiso : ∀ u ∈ D, ∀ v ∈ D, q u v = 0 := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, _, rfl⟩
    exact hDzero u hu v
  have hnegE : NegativeOn q E := by
    rintro _ ⟨u, hu, rfl⟩ h₀
    rw [heq]
    exact negativeOn_lowerSpectralSpace (H10 Ω) s u hu (fun h => h₀ (by rw [h, map_zero]))
  have hdimE : Module.finrank ℂ E = dirichletCountLT Ω s := eE.finrank_eq.symm.trans eL.finrank_eq
  have hdimD : Module.finrank ℂ D = Module.finrank ℂ (dirichletEigenspace Ω s) :=
    eD.finrank_eq.symm.trans eZ.finrank_eq
  have hbound := ambient_index_bound hq hR (hasNegativeIndex_helmholtzForm hcM s) hbD hbE hDE hiso hnegE
  have hLE : dirichletCountLE Ω s = Module.finrank ℂ E + Module.finrank ℂ D := by
    rw [hdimE, hdimD]
    exact finrank_eigenvalueSubspaceLE hcΩ s
  exact hLE.symm ▸ hbound

theorem dirichletCountLT_pos_of_dirichletResonance (hΩM : Ω ≤ M)
    (hcM : IsCompactOperator (formInclusion (H10 M))) {s : ℝ} (hreg : dirichletEigenspace M s = ⊥)
    {u : H1 Ω} (hd : u ∈ dirichletEigenspace Ω s) (hu : u ≠ 0) : 0 < dirichletCountLT M s := by
  let q := pullbackForm (helmholtzForm M s) (H10 M).subtype
  let x : H10 Ω := ⟨u, hd.1⟩
  let e := extendH10 hΩM x
  have hqe : q e e = 0 := (helmholtzForm_extendH10 hΩM s x x).trans (hd.2 u hd.1)
  have hq : q.IsSymm := ⟨fun a b => (helmholtzForm_isSymm M s).eq (a : H1 M) (b : H1 M)⟩
  have herad : e ∉ radical q := by
    rw [radical_pullback_dirichletForm hreg]
    intro h
    have he : e = 0 := (Submodule.mem_bot ℂ).mp h
    have hxeq : x = 0 := extendH10_injective hΩM (he.trans (map_zero _).symm)
    exact hu (congrArg Subtype.val hxeq)
  obtain ⟨v, hv⟩ := exists_negative_vector_of_isotropic hq herad hqe
  have hne : v ≠ 0 := fun he => by simp [he] at hv
  have hdim := (hasNegativeIndex_helmholtzForm hcM s).1 (ℂ ∙ v) le_top inferInstance
    (NegativeOn.span_singleton hv)
  rw [finrank_span_singleton hne] at hdim
  exact hdim

end PlanarEigenvalueComparison
