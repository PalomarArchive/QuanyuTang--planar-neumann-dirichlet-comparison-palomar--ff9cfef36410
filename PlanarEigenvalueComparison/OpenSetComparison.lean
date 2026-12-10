module

public import PlanarEigenvalueComparison.Main
public import PlanarEigenvalueComparison.ComponentSpectrum

/-! # Strict comparison on bounded planar Lipschitz open sets -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Set TopologicalSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

private theorem le_neumannCountLT_of_neumannEigenvalue_lt (hΩ : IsAdmissible (Ω : Set Point))
    {k : ℕ} {s : ℝ} (hk : 1 ≤ k) (hs : neumannEigenvalue Ω k < s) : k ≤ neumannCountLT Ω s := by
  let V : Submodule ℂ (H1 Ω) := ⊤
  let _ : CompleteSpace V :=
    (isClosed_univ : IsClosed (univ : Set (H1 Ω))).isComplete.completeSpace_coe
  have hcompact := formInclusion_isCompact V hΩ.2.2.1 hΩ.2.2.2
  let _ : Module.Finite ℂ (eigenvalueSubspaceLT V s) := finite_eigenvalueSubspaceLT hcompact s
  have hsub : eigenvalueSubspaceLE V (neumannEigenvalue Ω k) ≤ eigenvalueSubspaceLT V s := by
    unfold eigenvalueSubspaceLE eigenvalueSubspaceLT
    exact iSup_le fun r =>
      le_iSup (fun t : Iio s => eigenspace V t) ⟨r.val, r.property.trans_lt hs⟩
  have hcount := (neumannEigenvalue_attained hΩ hk).2.trans (Submodule.rank_mono hsub)
  rw [← Module.finrank_eq_rank] at hcount
  exact_mod_cast hcount

private theorem dirichletCountLE_add_two_le_neumannCountLT (hΩ : IsAdmissible (Ω : Set Point)) {s : ℝ}
    (hd : 0 < dirichletCountLE Ω s) : dirichletCountLE Ω s + 2 ≤ neumannCountLT Ω s := by
  let k := dirichletCountLE Ω s
  have hk : 1 ≤ k := hd
  have hc : IsCompactOperator (formInclusion (H10 Ω)) := H10.isCompactOperator_value _ hΩ.2.2.1 hΩ.2.2.2
  let _ : Module.Finite ℂ (eigenvalueSubspaceLE (H10 Ω) s) := finite_eigenvalueSubspaceLE hc s
  have hrank : (k : Cardinal) ≤ Module.rank ℂ (eigenvalueSubspaceLE (H10 Ω) s) := by
    rw [← Module.finrank_eq_rank]
    exact le_rfl
  have hdle : dirichletEigenvalue Ω k ≤ s := orderedEigenvalue_le_of_rank hk hrank
  have hn := (neumannEigenvalue_add_two_lt_dirichletEigenvalue hΩ hk).trans_le hdle
  exact le_neumannCountLT_of_neumannEigenvalue_lt hΩ (by omega) hn

private theorem dirichletCountLE_add_one_le_neumannCountLT (hΩ : IsAdmissible (Ω : Set Point))
    {s : ℝ} (hs : 0 < s) : dirichletCountLE Ω s + 1 ≤ neumannCountLT Ω s := by
  by_cases hd : 0 < dirichletCountLE Ω s
  · have h := dirichletCountLE_add_two_le_neumannCountLT hΩ hd
    omega
  · have hzero : dirichletCountLE Ω s = 0 := Nat.eq_zero_of_not_pos hd
    rw [hzero, zero_add]
    exact le_neumannCountLT_of_neumannEigenvalue_lt hΩ le_rfl ((neumannEigenvalue_one_eq_zero hΩ).trans_lt hs)

private theorem dirichletEigenvalue_pos_and_le_count (hΩ : IsBoundedLipschitzOpenSet (Ω : Set Point))
    {k : ℕ} (hk : 1 ≤ k) :
    0 < dirichletEigenvalue Ω k ∧ k ≤ dirichletCountLE Ω (dirichletEigenvalue Ω k) := by
  let s := dirichletEigenvalue Ω k
  have hc : IsCompactOperator (formInclusion (H10 Ω)) := H10.isCompactOperator_value _ hΩ.2.2.1 hΩ.2.2.2
  obtain ⟨hD, hrank⟩ := orderedEigenvalue_attained hc hk (exists_spectral_level hΩ.2.1 le_rfl hc k)
  change dirichletEigenspace Ω s ≠ ⊥ at hD
  change (k : Cardinal) ≤ Module.rank ℂ (eigenvalueSubspaceLE (H10 Ω) s) at hrank
  let _ : Module.Finite ℂ (eigenvalueSubspaceLE (H10 Ω) s) := finite_eigenvalueSubspaceLE hc s
  refine ⟨?_, ?_⟩
  · change 0 < s
    by_contra! hn
    rcases lt_or_eq_of_le hn with hlt | heq
    · exact hD (eigenspace_eq_bot_of_neg (H10 Ω) hlt)
    · exact hD (heq.symm ▸ dirichletEigenspace_zero_eq_bot hΩ.2.2.1)
  · rw [← Module.finrank_eq_rank] at hrank
    exact_mod_cast hrank

set_option maxHeartbeats 2000000 in
private theorem dirichletCountLE_add_components_succ_le_neumannCountLT
    [Fintype (openComponents (Ω : Set Point))] (hΩ : IsBoundedLipschitzOpenSet (Ω : Set Point))
    {s : ℝ} (hs : 0 < s) (hD : 0 < dirichletCountLE Ω s) :
    dirichletCountLE Ω s + Fintype.card (openComponents (Ω : Set Point)) + 1 ≤ neumannCountLT Ω s := by
  classical
  let D (C : openComponents (Ω : Set Point)) := dirichletCountLE (componentDomain C) s
  let N (C : openComponents (Ω : Set Point)) := neumannCountLT (componentDomain C) s
  have hDsum : dirichletCountLE Ω s = ∑ C, D C := dirichletCountLE_eq_sum_openComponents hΩ s
  obtain ⟨C₀, hC₀⟩ : ∃ C, 0 < D C := by
    by_contra! h
    have hall : ∀ C, D C = 0 := fun C => Nat.eq_zero_of_not_pos (not_lt.mpr (h C))
    exact hD.ne' (hDsum.trans (by simp [hall]))
  have hper (C : openComponents (Ω : Set Point)) : D C + 1 + (if C = C₀ then 1 else 0) ≤ N C := by
    have hC := isAdmissible_componentDomain hΩ C
    by_cases heq : C = C₀
    · subst C
      have hif : (if C₀ = C₀ then (1 : ℕ) else 0) = 1 := by simp
      rw [hif]
      exact dirichletCountLE_add_two_le_neumannCountLT hC hC₀
    · simpa only [ite_eq_right heq, add_zero] using dirichletCountLE_add_one_le_neumannCountLT hC hs
  rw [hDsum, neumannCountLT_eq_sum_openComponents hΩ]
  change (∑ C, D C) + _ + 1 ≤ ∑ C, N C
  calc
    _ = ∑ C, (D C + 1 + (if C = C₀ then 1 else 0)) := by
      simp [Finset.sum_add_distrib]
    _ ≤ _ := Finset.sum_le_sum fun C _ => hper C

set_option maxHeartbeats 1900000 in
private theorem neumann_lt_dirichlet_of_le_component_shift
    (hΩ : IsBoundedLipschitzOpenSet (Ω : Set Point)) {j k : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j)
    (hjle : j ≤ k + Nat.card (openComponents (Ω : Set Point)) + 1) :
    neumannEigenvalue Ω j < dirichletEigenvalue Ω k := by
  classical
  let _ : Fintype (openComponents (Ω : Set Point)) := (finite_openComponents hΩ).fintype
  let s := dirichletEigenvalue Ω k
  obtain ⟨hs, hD⟩ := dirichletEigenvalue_pos_and_le_count hΩ hk
  change k ≤ dirichletCountLE Ω s at hD
  have hsD : 0 < dirichletCountLE Ω s := lt_of_lt_of_le Nat.zero_lt_one (hk.trans hD)
  have hN := dirichletCountLE_add_components_succ_le_neumannCountLT (s := s) hΩ hs hsD
  let V : Submodule ℂ (H1 Ω) := ⊤
  let _ : CompleteSpace V :=
    (isClosed_univ : IsClosed (univ : Set (H1 Ω))).isComplete.completeSpace_coe
  have hc := formInclusion_isCompact V hΩ.2.2.1 hΩ.2.2.2
  let _ : Module.Finite ℂ (eigenvalueSubspaceLT V s) := finite_eigenvalueSubspaceLT hc s
  rw [Nat.card_eq_fintype_card] at hjle
  refine orderedEigenvalue_lt_of_strict_rank hc hj ?_
  rw [← Module.finrank_eq_rank]
  exact_mod_cast (show j ≤ neumannCountLT Ω s from by omega)

/-- A nonempty bounded planar Lipschitz open set with `r` connected components
admits a strict shift of `r + 1` in the Neumann spectrum. -/
theorem neumannEigenvalue_add_components_succ_lt_dirichletEigenvalue
    (hΩ : IsBoundedLipschitzOpenSet (Ω : Set Point)) {k : ℕ} (hk : 1 ≤ k) :
    neumannEigenvalue Ω (k + Nat.card (openComponents (Ω : Set Point)) + 1) < dirichletEigenvalue Ω k :=
  neumann_lt_dirichlet_of_le_component_shift hΩ hk (by omega) le_rfl

/-- The strict two-place shift on every nonempty bounded planar Lipschitz open set. -/
theorem neumannEigenvalue_add_two_lt_dirichletEigenvalue_of_isBoundedLipschitzOpenSet
    (hΩ : IsBoundedLipschitzOpenSet (Ω : Set Point)) {k : ℕ} (hk : 1 ≤ k) :
    neumannEigenvalue Ω (k + 2) < dirichletEigenvalue Ω k := by
  classical
  let _ : Fintype (openComponents (Ω : Set Point)) := (finite_openComponents hΩ).fintype
  obtain ⟨x, hx⟩ := hΩ.2.1
  obtain ⟨C, _⟩ := exists_mem_openComponent (Ω := Ω) hx
  have hcard : 0 < Nat.card (openComponents (Ω : Set Point)) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨C⟩
  exact neumann_lt_dirichlet_of_le_component_shift hΩ hk (by omega) (by omega)

end PlanarEigenvalueComparison
