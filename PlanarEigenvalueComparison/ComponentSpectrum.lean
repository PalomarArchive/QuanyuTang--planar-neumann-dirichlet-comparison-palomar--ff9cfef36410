module

public import PlanarEigenvalueComparison.ComponentSobolev
public import PlanarEigenvalueComparison.ResonantIndex
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Additivity of spectral counts over connected components -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Set TopologicalSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}
variable {V : Submodule ℂ (H1 Ω)}
variable {W : ∀ C : openComponents (Ω : Set Point), Submodule ℂ (H1 (componentDomain C))}

private theorem restrictToComponent_mem_eigenspace
    (C : openComponents (Ω : Set Point)) (s : ℝ)
    (hR : ∀ u ∈ V, restrictToComponent C u ∈ W C)
    (hE : ∀ v ∈ W C, extendFromComponent C v ∈ V)
    {u : H1 Ω} (hu : u ∈ eigenspace V s) : restrictToComponent C u ∈ eigenspace (W C) s := by
  refine ⟨hR u hu.1, fun v hv => ?_⟩
  rw [← helmholtzForm_extendFromComponent_left C s]
  exact hu.2 _ (hE v hv)

private theorem extendFromComponent_mem_eigenspace
    (C : openComponents (Ω : Set Point)) (s : ℝ)
    (hR : ∀ u ∈ V, restrictToComponent C u ∈ W C)
    (hE : ∀ v ∈ W C, extendFromComponent C v ∈ V)
    {u : H1 (componentDomain C)} (hu : u ∈ eigenspace (W C) s) :
    extendFromComponent C u ∈ eigenspace V s := by
  refine ⟨hE u hu.1, fun v hv => ?_⟩
  rw [helmholtzForm_extendFromComponent_right C s]
  exact hu.2 _ (hR v hv)

private theorem map_iSup_eigenspace_le {U : Opens Point} (J : Set ℝ)
    (V : Submodule ℂ (H1 Ω)) (W : Submodule ℂ (H1 U)) (f : H1 Ω →ₗ[ℂ] H1 U)
    (hf : ∀ s u, u ∈ eigenspace V s → f u ∈ eigenspace W s) :
    (⨆ s : J, eigenspace V s).map f ≤ ⨆ s : J, eigenspace W s := by
  rw [Submodule.map_iSup]
  refine iSup_le fun s => (Submodule.map_le_iff_le_comap.mpr fun u hu => ?_)
  exact le_iSup (fun s : J => eigenspace W s) s (hf s u hu)

set_option maxHeartbeats 2300000 in
private def spectralSubspaceEquivPi [Fintype (openComponents (Ω : Set Point))] (J : Set ℝ)
    (V : Submodule ℂ (H1 Ω)) (W : ∀ C : openComponents (Ω : Set Point), Submodule ℂ (H1 (componentDomain C)))
    (hR : ∀ C u, u ∈ V → restrictToComponent C u ∈ W C)
    (hE : ∀ C v, v ∈ W C → extendFromComponent C v ∈ V) :
    (⨆ s : J, eigenspace V s : Submodule ℂ (H1 Ω)) ≃ₗ[ℂ]
      (∀ C : openComponents (Ω : Set Point), (⨆ s : J, eigenspace (W C) s : Submodule ℂ (H1 (componentDomain C)))) := by
  classical
  let S := ⨆ s : J, eigenspace V s
  let T (C : openComponents (Ω : Set Point)) := ⨆ s : J, eigenspace (W C) s
  have hRS (C : openComponents (Ω : Set Point)) : S.map (restrictToComponent C).toLinearMap ≤ T C :=
    map_iSup_eigenspace_le J V (W C) (restrictToComponent C).toLinearMap fun s _ hu =>
      restrictToComponent_mem_eigenspace C s (hR C) (hE C) hu
  have hES (C : openComponents (Ω : Set Point)) : (T C).map (extendFromComponent C).toLinearMap ≤ S :=
    map_iSup_eigenspace_le J (W C) V (extendFromComponent C).toLinearMap fun s _ hu =>
      extendFromComponent_mem_eigenspace C s (hR C) (hE C) hu
  let R : S →ₗ[ℂ] (∀ C, T C) := LinearMap.pi fun C =>
    ((restrictToComponent C).toLinearMap.comp S.subtype).codRestrict (T C) fun u =>
      hRS C (Submodule.mem_map_of_mem u.property)
  refine LinearEquiv.ofBijective R ⟨?_, ?_⟩
  · intro u v heq
    apply Subtype.ext
    apply eq_of_restrictToComponents_eq
    intro C
    exact congrArg (fun w : ∀ D, T D => (w C).val) heq
  · intro u
    let v := ∑ C, extendFromComponent C (u C).val
    have hv : v ∈ S := Submodule.sum_mem S fun C _ => hES C (Submodule.mem_map_of_mem (u C).property)
    refine ⟨⟨v, hv⟩, ?_⟩
    funext C
    apply Subtype.ext
    exact restrictToComponent_sum_extend (fun C => (u C).val) C

set_option maxHeartbeats 1600000 in
/-- The number of Dirichlet eigenvalues at or below a threshold is additive. -/
theorem dirichletCountLE_eq_sum_openComponents [Fintype (openComponents (Ω : Set Point))]
    (hΩ : IsBoundedLipschitzOpenSet (Ω : Set Point)) (s : ℝ) :
    dirichletCountLE Ω s = ∑ C : openComponents (Ω : Set Point), dirichletCountLE (componentDomain C) s := by
  let D (C : openComponents (Ω : Set Point)) := H10 (componentDomain C)
  let _ : ∀ C : openComponents (Ω : Set Point),
      Module.Finite ℂ (⨆ r : Iic s, eigenspace (D C) r : Submodule ℂ (H1 (componentDomain C))) := fun C => by
    have hC := isAdmissible_componentDomain hΩ C
    exact finite_eigenvalueSubspaceLE (H10.isCompactOperator_value _ hC.2.2.1 hC.2.2.2) s
  let e := spectralSubspaceEquivPi (Iic s) (H10 Ω) D
    (fun C _ hu => restrictToComponent_mem_H10 C hu) (fun C _ hu => extendFromComponent_mem_H10 C hu)
  change Module.finrank ℂ (eigenvalueSubspaceLE (H10 Ω) s) =
    ∑ C : openComponents (Ω : Set Point), Module.finrank ℂ (eigenvalueSubspaceLE (D C) s)
  exact e.finrank_eq.trans (Module.finrank_pi_fintype ℂ)

set_option maxHeartbeats 1600000 in
/-- The number of Neumann eigenvalues strictly below a threshold is additive. -/
theorem neumannCountLT_eq_sum_openComponents [Fintype (openComponents (Ω : Set Point))]
    (hΩ : IsBoundedLipschitzOpenSet (Ω : Set Point)) (s : ℝ) :
    neumannCountLT Ω s = ∑ C : openComponents (Ω : Set Point), neumannCountLT (componentDomain C) s := by
  let N (C : openComponents (Ω : Set Point)) : Submodule ℂ (H1 (componentDomain C)) := ⊤
  let _ : ∀ C : openComponents (Ω : Set Point),
      Module.Finite ℂ (⨆ r : Iio s, eigenspace (N C) r : Submodule ℂ (H1 (componentDomain C))) := fun C => by
    have hC := isAdmissible_componentDomain hΩ C
    let _ : CompleteSpace (N C) :=
      (isClosed_univ : IsClosed (univ : Set (H1 (componentDomain C)))).isComplete.completeSpace_coe
    exact finite_eigenvalueSubspaceLT (formInclusion_isCompact _ hC.2.2.1 hC.2.2.2) s
  let e := spectralSubspaceEquivPi (Iio s) (⊤ : Submodule ℂ (H1 Ω)) N
    (fun _ _ _ => Submodule.mem_top) (fun _ _ _ => Submodule.mem_top)
  change Module.finrank ℂ (eigenvalueSubspaceLT (⊤ : Submodule ℂ (H1 Ω)) s) =
    ∑ C : openComponents (Ω : Set Point), Module.finrank ℂ (eigenvalueSubspaceLT (N C) s)
  exact e.finrank_eq.trans (Module.finrank_pi_fintype ℂ)

end PlanarEigenvalueComparison
