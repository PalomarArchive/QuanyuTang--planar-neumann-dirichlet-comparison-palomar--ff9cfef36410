module

public import PlanarEigenvalueComparison.CompactForm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith

/-! # Finiteness of separated spectral tails -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter Metric Module.End Set TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem exists_unit_eigenvector {T : V →L[ℂ] V} {r : ℂ}
    (h : HasEigenvalue T.toLinearMap r) : ∃ x : V, ‖x‖ = 1 ∧ T x = r • x := by
  obtain ⟨v, hv, hne⟩ := h.exists_hasEigenvector
  have hTv : T v = r • v := Module.End.mem_eigenspace_iff.mp hv
  let c : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ)
  refine ⟨c • v, ?_, ?_⟩
  · rw [norm_smul]
    have hnorm : ‖c‖ = ‖v‖⁻¹ := by
      simp [c, Complex.norm_real]
    rw [hnorm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  · rw [map_smul, hTv, smul_comm c r]

/-- For a compact self-adjoint operator, only finitely many eigenvalues lie
above any strictly positive threshold. -/
theorem finite_eigenvalues_ge_of_compact_symmetric {T : V →L[ℂ] V}
    (hT : IsCompactOperator T) (hsymm : T.IsSymmetric) {δ : ℝ} (hδ : 0 < δ) :
    {r : ℝ | δ ≤ r ∧ HasEigenvalue T.toLinearMap (r : ℂ)}.Finite := by
  classical
  let S : Set ℝ := {r | δ ≤ r ∧ HasEigenvalue T.toLinearMap (r : ℂ)}
  by_contra hfin
  have : Infinite S := Set.infinite_coe_iff.mpr hfin
  let r := Infinite.natEmbedding S
  have hE (n : ℕ) : ∃ x : V, ‖x‖ = 1 ∧ T x = ((r n : ℝ) : ℂ) • x :=
    exists_unit_eigenvector (r n).property.2
  choose x hx hTx using fun n => hE n
  have hdist (i j : ℕ) (hij : i ≠ j) : δ ≤ dist (T (x i)) (T (x j)) := by
    have hr : ((r i : ℝ) : ℂ) ≠ ((r j : ℝ) : ℂ) := fun h =>
      hij (r.injective (Subtype.ext (Complex.ofReal_injective h)))
    have horth : ⟪x i, x j⟫_ℂ = 0 :=
      hsymm.orthogonalFamily_eigenspaces hr
        ⟨x i, Module.End.mem_eigenspace_iff.mpr (hTx i)⟩
        ⟨x j, Module.End.mem_eigenspace_iff.mpr (hTx j)⟩
    have hpair : ⟪x i, T (x i) - T (x j)⟫_ℂ = ((r i : ℝ) : ℂ) := by
      rw [inner_sub_right, hTx i, hTx j, inner_smul_right, inner_smul_right, horth,
        inner_self_eq_norm_sq_to_K, hx i]
      simp
    have hbound := norm_inner_le_norm (𝕜 := ℂ) (x i) (T (x i) - T (x j))
    rw [hpair, hx i, one_mul, Complex.norm_real, Real.norm_eq_abs] at hbound
    rw [dist_eq_norm]
    exact (r i).property.1.trans ((le_abs_self _).trans hbound)
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact (1 : ℝ)
  have hxK (n : ℕ) : T (x n) ∈ K := hTK ⟨x n, by simp [hx n], rfl⟩
  obtain ⟨z, _, u, hu, hlim⟩ := hK.tendsto_subseq hxK
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq δ hδ
  have hlt := hn (n + 1) (Nat.le_succ n)
  have hne : u (n + 1) ≠ u n := fun he => Nat.succ_ne_self n (hu.injective he)
  exact (not_lt_of_ge (hdist _ _ hne)) hlt

set_option maxHeartbeats 1700000 in
/-- The weak Laplace spectrum has finitely many distinct values below any
fixed real bound whenever the form inclusion is compact. -/
theorem finite_weak_eigenvalues_le {Ω : Opens Point} {E : Submodule ℂ (H1 Ω)} [CompleteSpace E]
    (hcomp : IsCompactOperator (formInclusion E)) (b : ℝ) :
    {s : ℝ | s ≤ b ∧ eigenspace E s ≠ ⊥}.Finite := by
  by_cases hb : b < 0
  · have h : {s : ℝ | s ≤ b ∧ eigenspace E s ≠ ⊥} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro s hs
      exact hs.2 (eigenspace_eq_bot_of_neg E (hs.1.trans_lt hb))
    rw [h]
    exact finite_empty
  let j := formInclusion E
  let T := gramOperator j
  let δ : ℝ := (b + 1)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by linarith)
  have hFinite := finite_eigenvalues_ge_of_compact_symmetric (gramOperator_isCompact hcomp)
    (gramOperator_isSymmetric j) hδ
  refine Set.Finite.of_injOn (f := fun s : ℝ => (s + 1)⁻¹) ?_ ?_ hFinite
  · intro s hs
    obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs.2
    have hs₀ : 0 ≤ s := nonneg_of_mem_eigenspace hv hv₀
    have hpos : 0 < s + 1 := by linarith
    have hle : s + 1 ≤ b + 1 := by linarith [hs.1]
    have hδs : δ ≤ (s + 1)⁻¹ := inv_anti₀ hpos hle
    let u : E := ⟨v, hv.1⟩
    have hu₀ : u ≠ 0 := fun h => hv₀ (congrArg Subtype.val h)
    have hshift : shiftedGram j ((s : ℂ) + 1) u = 0 :=
      (mem_eigenspace_iff_shiftedGram_eq_zero s u).mp hv
    have hnz : (s : ℂ) + 1 ≠ 0 := by
      simpa only [Complex.ofReal_add, Complex.ofReal_one] using Complex.ofReal_ne_zero.mpr hpos.ne'
    have hRec : (((s + 1)⁻¹ : ℝ) : ℂ) = ((s : ℂ) + 1)⁻¹ := by
      rw [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one]
    have hTu : T u = (((s + 1)⁻¹ : ℝ) : ℂ) • u :=
      hRec.symm ▸ gramOperator_apply_of_shiftedGram_eq_zero hnz hshift
    exact ⟨hδs, Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hTu, hu₀⟩⟩
  · intro s _ t _ h
    exact add_right_cancel (inv_injective h)

end PlanarEigenvalueComparison
