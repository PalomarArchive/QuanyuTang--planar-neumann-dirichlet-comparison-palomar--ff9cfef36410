module

public import PlanarEigenvalueComparison.DiscreteSpectrum
import Mathlib.Data.Finset.Max
import Mathlib.RingTheory.Finiteness.Lattice

/-! # Ordering the weak spectrum with multiplicity -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Set TopologicalSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point} {V : Submodule ℂ (H1 Ω)}

theorem eigenvalueSubspaceLE_mono (V : Submodule ℂ (H1 Ω)) : Monotone (eigenvalueSubspaceLE V) := by
  intro a b hab
  apply iSup_le
  intro r
  exact le_iSup_of_le ⟨r.val, r.property.trans hab⟩ le_rfl

/-- The total weak eigenspace below a finite threshold is finite-dimensional. -/
theorem finite_eigenvalueSubspaceLE [CompleteSpace V] (hc : IsCompactOperator (formInclusion V)) (b : ℝ) :
    Module.Finite ℂ (eigenvalueSubspaceLE V b) := by
  let S : Set ℝ := {r | r ≤ b ∧ eigenspace V r ≠ ⊥}
  let _ : Fintype S := (finite_weak_eigenvalues_le hc b).fintype
  let _ (r : S) : Module.Finite ℂ (eigenspace V r) := finite_weakEigenspace hc r
  have hEq : eigenvalueSubspaceLE V b = ⨆ r : S, eigenspace V r := by
    apply le_antisymm
    · apply iSup_le
      intro r
      by_cases hr : eigenspace V r = ⊥
      · rw [hr]
        exact bot_le
      · exact le_iSup (fun a : S => eigenspace V a) ⟨r.val, r.property, hr⟩
    · apply iSup_le
      intro r
      exact le_iSup (fun a : Iic b => eigenspace V a) ⟨r.val, r.property.1⟩
  rw [hEq]
  infer_instance

/-- The maximum weak eigenvalue at or below a threshold that has positive
spectral count. Its inclusive eigenspace span is the same as the threshold's. -/
theorem exists_last_weakEigenvalue_le [CompleteSpace V]
    (hc : IsCompactOperator (formInclusion V)) {b : ℝ}
    (hb : eigenvalueSubspaceLE V b ≠ ⊥) :
    ∃ r : ℝ, r ≤ b ∧ eigenspace V r ≠ ⊥ ∧ eigenvalueSubspaceLE V r = eigenvalueSubspaceLE V b := by
  classical
  let S : Set ℝ := {r | r ≤ b ∧ eigenspace V r ≠ ⊥}
  have hfinite : S.Finite := finite_weak_eigenvalues_le hc b
  have hnonempty : S.Nonempty := by
    by_contra h
    apply hb (le_antisymm ?_ bot_le)
    apply iSup_le
    intro r
    by_contra hr
    exact h ⟨r, r.property, fun he => hr he.le⟩
  let r := hfinite.toFinset.max' (hfinite.toFinset_nonempty.mpr hnonempty)
  have hr : r ∈ S := hfinite.mem_toFinset.mp (Finset.max'_mem _ _)
  refine ⟨r, hr.1, hr.2, le_antisymm (eigenvalueSubspaceLE_mono V hr.1) ?_⟩
  apply iSup_le
  intro y
  by_cases hy : eigenspace V y = ⊥
  · rw [hy]
    exact bot_le
  have hyS : y.val ∈ S := ⟨y.property, hy⟩
  have hyr : y.val ≤ r := Finset.le_max' _ _ (hfinite.mem_toFinset.mpr hyS)
  exact le_iSup_of_le ⟨y.val, hyr⟩ le_rfl

private theorem eigenvalueSubspaceLE_ne_bot_of_rank {b : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hr : (k : Cardinal) ≤ Module.rank ℂ (eigenvalueSubspaceLE V b)) :
    eigenvalueSubspaceLE V b ≠ ⊥ := by
  intro he
  rw [he, rank_bot] at hr
  exact (not_le_of_gt (by exact_mod_cast (zero_lt_one.trans_le hk) : (0 : Cardinal) < k)) hr

/-- When the spectrum supplies at least `k` entries, the infimum defining the
ordered value is attained at a weak eigenvalue and the count there is at least `k`. -/
theorem orderedEigenvalue_attained [CompleteSpace V] (hc : IsCompactOperator (formInclusion V))
    {k : ℕ} (hk : 1 ≤ k) (hlevels : ∃ b : ℝ, (k : Cardinal) ≤ Module.rank ℂ (eigenvalueSubspaceLE V b)) :
    eigenspace V (orderedEigenvalue V k) ≠ ⊥ ∧
      (k : Cardinal) ≤ Module.rank ℂ (eigenvalueSubspaceLE V (orderedEigenvalue V k)) := by
  classical
  obtain ⟨b, hb⟩ := hlevels
  let P : Set ℝ := {r | (k : Cardinal) ≤ Module.rank ℂ (eigenvalueSubspaceLE V r)}
  let S : Set ℝ := {r | r ≤ b ∧ eigenspace V r ≠ ⊥} ∩ P
  have hfin : S.Finite := (finite_weak_eigenvalues_le hc b).subset (inter_subset_left)
  have hne : S.Nonempty := by
    obtain ⟨r, hrb, hr, hEq⟩ := exists_last_weakEigenvalue_le hc (eigenvalueSubspaceLE_ne_bot_of_rank hk hb)
    exact ⟨r, ⟨hrb, hr⟩, by change (k : Cardinal) ≤ Module.rank ℂ (eigenvalueSubspaceLE V r); rwa [hEq]⟩
  let d := hfin.toFinset.min' (hfin.toFinset_nonempty.mpr hne)
  have hd : d ∈ S := hfin.mem_toFinset.mp (Finset.min'_mem _ _)
  have hleast (t : ℝ) (ht : t ∈ P) : d ≤ t := by
    by_cases htb : t ≤ b
    · obtain ⟨r, hrt, hr, heq⟩ := exists_last_weakEigenvalue_le hc (eigenvalueSubspaceLE_ne_bot_of_rank hk ht)
      have hrS : r ∈ S := ⟨⟨hrt.trans htb, hr⟩, by
        change (k : Cardinal) ≤ Module.rank ℂ (eigenvalueSubspaceLE V r)
        rwa [heq]⟩
      exact (Finset.min'_le _ r (hfin.mem_toFinset.mpr hrS)).trans hrt
    · exact hd.1.1.trans (le_of_not_ge htb)
  have hEq : orderedEigenvalue V k = d :=
    le_antisymm (orderedEigenvalue_le_of_rank hk hd.2) (le_csInf ⟨d, hd.2⟩ hleast)
  rw [hEq]
  exact ⟨hd.1.2, hd.2⟩

/-- The span of weak eigenspaces strictly below a real threshold. -/
def eigenvalueSubspaceLT (V : Submodule ℂ (H1 Ω)) (s : ℝ) : Submodule ℂ (H1 Ω) :=
  ⨆ r : Iio s, eigenspace V r

/-- The strict spectral count bounds the ordered eigenvalue strictly, including
when the threshold itself is also an eigenvalue. -/
theorem orderedEigenvalue_lt_of_strict_rank [CompleteSpace V] (hc : IsCompactOperator (formInclusion V))
    {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hrank : (k : Cardinal) ≤ Module.rank ℂ (eigenvalueSubspaceLT V s)) :
    orderedEigenvalue V k < s := by
  classical
  let S : Set ℝ := {r | r < s ∧ eigenspace V r ≠ ⊥}
  have hfin : S.Finite := (finite_weak_eigenvalues_le hc s).subset fun _ h => ⟨h.1.le, h.2⟩
  have hne : S.Nonempty := by
    by_contra h
    have hbot : eigenvalueSubspaceLT V s = ⊥ := by
      apply le_antisymm _ bot_le
      apply iSup_le
      intro r
      by_contra hr
      exact h ⟨r, r.property, fun he => hr he.le⟩
    rw [hbot, rank_bot] at hrank
    exact (not_le_of_gt (by exact_mod_cast (zero_lt_one.trans_le hk) : (0 : Cardinal) < k)) hrank
  let r := hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne)
  have hr : r ∈ S := hfin.mem_toFinset.mp (Finset.max'_mem _ _)
  have hle : eigenvalueSubspaceLT V s ≤ eigenvalueSubspaceLE V r := by
    apply iSup_le
    intro y
    by_cases hy : eigenspace V y = ⊥
    · rw [hy]
      exact bot_le
    have hyr : y.val ≤ r := Finset.le_max' _ _ (hfin.mem_toFinset.mpr ⟨y.property, hy⟩)
    exact le_iSup_of_le ⟨y.val, hyr⟩ le_rfl
  exact (orderedEigenvalue_le_of_rank hk (hrank.trans (Submodule.rank_mono hle))).trans_lt hr.1

end PlanarEigenvalueComparison
