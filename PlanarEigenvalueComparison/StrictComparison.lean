module

public import PlanarEigenvalueComparison.ResonantIndex
public import PlanarEigenvalueComparison.LaplacianSpectrum
import PlanarEigenvalueComparison.PlaneWaveDirections

/-! # Passing from a negative Helmholtz subspace to spectral comparison -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open TopologicalSpace

namespace PlanarEigenvalueComparison

theorem count_comparison_of_negativeSubspace {Ω : Opens Point} (hΩ : IsAdmissible Ω) {s : ℝ}
    (hs : 0 ≤ s) {m : ℕ} (hm : 0 < m) {E : Submodule ℂ (H1 Ω)}
    (hE : E ≤ helmholtzSolutions Ω s) (hfin : Module.Finite ℂ E)
    (hneg : NegativeOn (helmholtzForm Ω s) E) (hdim : m ≤ Module.finrank ℂ E) :
    dirichletCountLE Ω s + m ≤ neumannCountLT Ω s := by
  have hi := (hasNegativeIndex_helmholtzSolutions hΩ hs).1.1 E hE hfin hneg
  omega

theorem neumannEigenvalue_add_lt_dirichletEigenvalue_of_negativeSubspace {Ω : Opens Point}
    (hΩ : IsAdmissible Ω) {k m : ℕ} (hk : 1 ≤ k) (hm : 0 < m) {E : Submodule ℂ (H1 Ω)}
    (hE : E ≤ helmholtzSolutions Ω (dirichletEigenvalue Ω k)) (hfin : Module.Finite ℂ E)
    (hneg : NegativeOn (helmholtzForm Ω (dirichletEigenvalue Ω k)) E) (hdim : m ≤ Module.finrank ℂ E) :
    neumannEigenvalue Ω (k + m) < dirichletEigenvalue Ω k := by
  let s := dirichletEigenvalue Ω k
  have hs : 0 < s := dirichletEigenvalue_pos hΩ hk
  have hcount := count_comparison_of_negativeSubspace hΩ hs.le hm hE hfin hneg hdim
  have hcD : IsCompactOperator (formInclusion (H10 Ω)) := H10.isCompactOperator_value Ω hΩ.2.2.1 hΩ.2.2.2
  let _ : Module.Finite ℂ (eigenvalueSubspaceLE (H10 Ω) s) := finite_eigenvalueSubspaceLE hcD s
  have hD : (k : Cardinal) ≤ Module.rank ℂ (eigenvalueSubspaceLE (H10 Ω) s) :=
    (dirichletEigenvalue_attained hΩ hk).2
  have hkD : k ≤ dirichletCountLE Ω s := by
    rw [← Module.finrank_eq_rank] at hD
    exact_mod_cast hD
  let V : Submodule ℂ (H1 Ω) := ⊤
  let _ : CompleteSpace V :=
    (isClosed_univ : IsClosed (Set.univ : Set (H1 Ω))).isComplete.completeSpace_coe
  have hcN := formInclusion_isCompact V hΩ.2.2.1 hΩ.2.2.2
  let _ : Module.Finite ℂ (eigenvalueSubspaceLT V s) := finite_eigenvalueSubspaceLT hcN s
  have hN : k + m ≤ Module.finrank ℂ (eigenvalueSubspaceLT V s) := by
    change k + m ≤ neumannCountLT Ω s
    omega
  refine orderedEigenvalue_lt_of_strict_rank hcN (by omega : 1 ≤ k + m) ?_
  rw [← Module.finrank_eq_rank]
  exact_mod_cast hN

/-- The negative direction supplied by two plane waves gives the strict
comparison with a one-place index shift. -/
theorem neumannEigenvalue_succ_lt_dirichletEigenvalue {Ω : Opens Point} (hΩ : IsAdmissible Ω)
    {k : ℕ} (hk : 1 ≤ k) : neumannEigenvalue Ω (k + 1) < dirichletEigenvalue Ω k := by
  let s := dirichletEigenvalue Ω k
  have hs : 0 < s := dirichletEigenvalue_pos hΩ hk
  obtain ⟨u, hu, hneg⟩ := exists_negative_helmholtz_direction hΩ.2.2.1 hΩ.2.1.nonempty hs
  have hu₀ : u ≠ 0 := fun h => by simp [h] at hneg
  exact neumannEigenvalue_add_lt_dirichletEigenvalue_of_negativeSubspace hΩ hk zero_lt_one
    ((Submodule.span_singleton_le_iff_mem u (helmholtzSolutions Ω s)).mpr hu)
    inferInstance (NegativeOn.span_singleton hneg) (finrank_span_singleton hu₀).ge

end PlanarEigenvalueComparison
