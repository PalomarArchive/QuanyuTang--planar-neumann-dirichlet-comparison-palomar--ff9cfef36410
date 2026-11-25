module

public import PlanarEigenvalueComparison.HyperbolicRemoval
public import PlanarEigenvalueComparison.ResonantDecomposition
public import PlanarEigenvalueComparison.SpectralIndex
public import PlanarEigenvalueComparison.Fourier

/-! # The index and radical on weak Helmholtz solutions -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open TopologicalSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

/-- The strict Dirichlet spectral count. -/
def dirichletCountLT (Ω : Opens Point) (s : ℝ) : ℕ :=
  Module.finrank ℂ (eigenvalueSubspaceLT (H10 Ω) s)

/-- The inclusive Dirichlet spectral count. -/
def dirichletCountLE (Ω : Opens Point) (s : ℝ) : ℕ :=
  Module.finrank ℂ (eigenvalueSubspaceLE (H10 Ω) s)

/-- The strict Neumann spectral count. -/
def neumannCountLT (Ω : Opens Point) (s : ℝ) : ℕ :=
  Module.finrank ℂ (eigenvalueSubspaceLT (⊤ : Submodule ℂ (H1 Ω)) s)

theorem radical_helmholtzForm (Ω : Opens Point) (s : ℝ) :
    radical (helmholtzForm Ω s) = neumannEigenspace Ω s := by
  change (⊤ : Submodule ℂ (H1 Ω)).orthogonalBilin (helmholtzForm Ω s) =
    ⊤ ⊓ (⊤ : Submodule ℂ (H1 Ω)).orthogonalBilin (helmholtzForm Ω s)
  rw [top_inf_eq]

theorem hasNegativeIndex_dirichlet (hc : IsCompactOperator (formInclusion (H10 Ω))) (s : ℝ) :
    HasNegativeIndex (helmholtzForm Ω s) (H10 Ω) (dirichletCountLT Ω s) :=
  (hasNegativeIndex_helmholtzForm hc s).of_subtype

theorem hasNegativeIndex_neumann (hΩ : IsAdmissible Ω) (s : ℝ) :
    HasNegativeIndex (helmholtzForm Ω s) ⊤ (neumannCountLT Ω s) := by
  let _ : CompleteSpace (⊤ : Submodule ℂ (H1 Ω)) :=
    (isClosed_univ : IsClosed (Set.univ : Set (H1 Ω))).isComplete.completeSpace_coe
  have hc := formInclusion_isCompact (⊤ : Submodule ℂ (H1 Ω)) hΩ.2.2.1 hΩ.2.2.2
  exact (hasNegativeIndex_helmholtzForm hc s).of_subtype

set_option maxHeartbeats 1250000 in
/-- The shifted form on the Helmholtz solutions has index equal to the strict
Neumann count less the inclusive Dirichlet count. -/
theorem hasNegativeIndex_helmholtzSolutions (hΩ : IsAdmissible Ω) {s : ℝ} (hs : 0 ≤ s) :
    HasNegativeIndex (helmholtzForm Ω s) (helmholtzSolutions Ω s)
      (neumannCountLT Ω s - dirichletCountLE Ω s) ∧
      helmholtzSolutions Ω s ⊓ (helmholtzSolutions Ω s).orthogonalBilin (helmholtzForm Ω s) =
        dirichletEigenspace Ω s ⊔ neumannEigenspace Ω s := by
  let q := helmholtzForm Ω s
  let D := dirichletEigenspace Ω s
  let X := D.orthogonalBilin q
  let H := helmholtzSolutions Ω s
  let Y := reducedDirichletSpace Ω s
  let n := neumannCountLT Ω s
  let d := dirichletCountLT Ω s
  have hq : q.IsSymm := helmholtzForm_isSymm Ω s
  have hc : IsCompactOperator (formInclusion (H10 Ω)) := H10.isCompactOperator_value Ω hΩ.2.2.1 hΩ.2.2.2
  let _ : Module.Finite ℂ D := finite_weakEigenspace hc s
  have hD : Disjoint D (radical q) := by
    rw [show radical q = neumannEigenspace Ω s from radical_helmholtzForm Ω s]
    exact disjoint_dirichlet_neumannEigenspace hΩ.2.2.1 s
  have hDsub : D ≤ H10 Ω := inf_le_left
  have hDzero (x : H1 Ω) (hx : x ∈ D) (y : H1 Ω) (hy : y ∈ H10 Ω) : q x y = 0 :=
    hq.eq_iff.mp (hx.2 y hy)
  have hiso : ∀ x ∈ D, ∀ y ∈ D, q x y = 0 := fun x hx y hy => hDzero x hx y (hDsub hy)
  obtain ⟨hidxX, hradX⟩ := hasNegativeIndex_orthogonal_of_isotropic hq hD hiso (hasNegativeIndex_neumann hΩ s)
  have hDidx : HasNegativeIndex q D 0 :=
    hasNegativeIndex_zero_of_nonnegative (fun x hx => by rw [hiso x hx x hx]; simp)
  have hYsub : Y ≤ H10 Ω := reducedDirichletSpace_le_H10 Ω s
  have hDir : HasNegativeIndex q (H10 Ω) d := hasNegativeIndex_dirichlet hc s
  obtain ⟨dY, hdY⟩ := exists_hasNegativeIndex_of_bound (hDir.1.mono hYsub)
  have hDY : Y ≤ D.orthogonalBilin q := fun _ hy x hx => hDzero x hx _ (hYsub hy)
  have hsumD := hDidx.sup_of_orthogonal hq hdY hDY
  have hcountY : dY = d := by
    rw [← H10_eq_dirichletEigenspace_sup_reduced s hs, zero_add] at hsumD
    exact hsumD.unique hDir
  have hX : X = Y ⊔ H := orthogonal_dirichletEigenspace_eq_sup hc s hs
  have hHX : H ≤ X := le_sup_right.trans hX.ge
  obtain ⟨r, hr⟩ := exists_hasNegativeIndex_of_bound (hidxX.1.mono hHX)
  have hYH : H ≤ Y.orthogonalBilin q := fun _ hx y hy => hx y (hYsub hy)
  have hsumX := hdY.sup_of_orthogonal hq hr hYH
  have hcnt : d + r = n - Module.finrank ℂ D := by
    rw [← hX, hcountY] at hsumX
    exact hsumX.unique hidxX
  have hdLE : dirichletCountLE Ω s = d + Module.finrank ℂ D := finrank_eigenvalueSubspaceLE hc s
  have hrval : r = n - dirichletCountLE Ω s := by omega
  refine ⟨hrval ▸ hr, ?_⟩
  have hDH : D ≤ H := inf_le_right
  have hNH : neumannEigenspace Ω s ≤ H := fun u hu v _ => hu.2 v Submodule.mem_top
  have hR : X ⊓ X.orthogonalBilin q = D ⊔ neumannEigenspace Ω s := by
    rwa [show radical q = neumannEigenspace Ω s from radical_helmholtzForm Ω s] at hradX
  suffices H ⊓ H.orthogonalBilin q = X ⊓ X.orthogonalBilin q from this.trans hR
  apply le_antisymm
  · refine le_inf (inf_le_left.trans hHX) ?_
    intro u hu
    rw [hX, Submodule.orthogonalBilin_sup]
    exact ⟨hYH hu.1, hu.2⟩
  · exact le_inf (hR.le.trans (sup_le hDH hNH)) (inf_le_right.trans (Submodule.orthogonalBilin_le (B := q) hHX))

end PlanarEigenvalueComparison
