module

public import PlanarEigenvalueComparison.ThresholdWaves
public import PlanarEigenvalueComparison.SeedSimilarity
public import PlanarEigenvalueComparison.StrictComparison

/-! # Strict comparison of the shifted planar Laplace eigenvalues -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Set TopologicalSpace

namespace PlanarEigenvalueComparison

set_option maxHeartbeats 3100000 in
/-- At each positive Dirichlet eigenvalue the Helmholtz form has at least
two negative directions among the weak Helmholtz solutions. -/
theorem exists_two_negative_helmholtz_directions {Ω : Opens Point} (hΩ : IsAdmissible Ω)
    {κ : ℝ} (hκ : 0 < κ) (hres : dirichletEigenspace Ω (κ ^ 2) ≠ ⊥) :
    ∃ E : Submodule ℂ (H1 Ω), Module.Finite ℂ E ∧ E ≤ helmholtzSolutions Ω (κ ^ 2) ∧
      NegativeOn (helmholtzForm Ω (κ ^ 2)) E ∧ 2 ≤ Module.finrank ℂ E := by
  classical
  by_contra htwo
  have hi : NegativeIndexAtMost (helmholtzForm Ω (κ ^ 2)) (helmholtzSolutions Ω (κ ^ 2)) 1 := by
    intro E hE hfin hneg
    by_contra! h
    exact htwo ⟨E, hfin, hE, hneg, h⟩
  obtain ⟨χ⟩ := exists_componentCutoffs hΩ
  obtain ⟨C, hC, _⟩ := existsUnique_unbounded_exteriorComponent hΩ.2.2.1
  let outer : exteriorComponents (Ω : Set Point) := ⟨C, hC.1⟩
  obtain ⟨K, hK, htr⟩ := exists_outer_seed hΩ χ outer hC.2 (pow_pos hκ 2)
  let seed : ThresholdSeed hΩ χ outer (κ ^ 2) := ⟨K, hK, htr⟩
  obtain ⟨S, hscale, htra, hKS⟩ := exists_isometricSeedAlignment hκ hK
  let Ω' := S.imageDomain Ω
  let hΩ' := admissible_similarity_image S Ω hΩ
  let χ' := similarityComponentCutoffs S Ω χ
  let outer' := similarityExteriorComponents S Ω outer
  obtain ⟨seed', hS⟩ := thresholdSeed_similarity S Ω hscale htra hΩ χ outer seed
  have hseed' : seed'.K = seedFrequency κ := hS.trans hKS
  have hCu' : ¬ Bornology.IsBounded (outer' : Set Point) := fun h =>
    hC.2 ((isBounded_similarityExteriorComponents_iff S Ω outer).mp h)
  have hCb' : ∀ C' : exteriorComponents (Ω' : Set Point), C' ≠ outer' → Bornology.IsBounded (C' : Set Point) := by
    intro C' hne
    by_contra hb
    obtain ⟨D, _, hD⟩ := existsUnique_unbounded_exteriorComponent hΩ'.2.2.1
    exact hne (Subtype.ext ((hD C'.val ⟨C'.property, hb⟩).trans (hD outer'.val ⟨outer'.property, hCu'⟩).symm))
  let _ : Fintype (exteriorComponents (Ω' : Set Point)) :=
    (finite_exteriorComponents Ω'.isOpen hΩ'.2.1.nonempty hΩ'.2.2.1 hΩ'.2.2.2).fintype
  obtain ⟨M, hM, hinside, hreg⟩ := exists_nonresonant_ambient_ball
    (bounded_exterior_of_unbounded_exteriorComponent hΩ'.2.2.1 outer'.property hCu') (pow_pos hκ 2)
  have hΩM : Ω' ≤ M := fun _ hx => hinside (le_filledDomain outer' hx)
  obtain ⟨u, hu, hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hres
  obtain ⟨v, hv⟩ := similarityPullbackH1_surjective S Ω u
  have hvD : v ∈ dirichletEigenspace Ω' (κ ^ 2) := by
    apply (mem_dirichletEigenspace_similarityPullbackH1 S Ω).mp
    simpa [hscale, hv] using hu
  have hv₀ : v ≠ 0 := by
    intro he
    exact hu₀ (by rwa [he, map_zero, eq_comm] at hv)
  have hi' : NegativeIndexAtMost (helmholtzForm Ω' (κ ^ 2)) (helmholtzSolutions Ω' (κ ^ 2)) 1 := by
    intro E hE hfin hneg
    obtain ⟨F, hF, hsol, hFneg, hdim⟩ := exists_negativeSubspace_similarityPullbackH1 S Ω
      (s := κ ^ 2) (r := Module.finrank ℂ E) ⟨E, hfin, hE, hneg, rfl⟩
    rw [hscale, one_pow, one_mul] at hsol hFneg
    exact hdim ▸ hi F hsol hF hFneg
  exact false_of_aligned_seed_index_one hΩ' χ' outer' hΩM hM hinside hCb' hκ seed' hseed' hreg hvD hv₀ hi'

/-- If `Ω` is a bounded connected Lipschitz domain in the Euclidean plane,
its `(k+2)`nd Neumann eigenvalue is strictly less than its `k`th Dirichlet
eigenvalue, with one-based indices and multiplicities. -/
theorem neumannEigenvalue_add_two_lt_dirichletEigenvalue {Ω : Opens Point} (hΩ : IsAdmissible (Ω : Set Point))
    {k : ℕ} (hk : 1 ≤ k) : neumannEigenvalue Ω (k + 2) < dirichletEigenvalue Ω k := by
  let s := dirichletEigenvalue Ω k
  have hs : 0 < s := dirichletEigenvalue_pos hΩ hk
  let κ := Real.sqrt s
  have hκ : 0 < κ := Real.sqrt_pos.mpr hs
  have hκ₂ : κ ^ 2 = s := Real.sq_sqrt hs.le
  have hD := (dirichletEigenvalue_attained hΩ hk).1
  obtain ⟨E, hfin, hE, hneg, hdim⟩ := exists_two_negative_helmholtz_directions hΩ hκ (hκ₂.symm ▸ hD)
  rw [hκ₂] at hE hneg
  exact neumannEigenvalue_add_lt_dirichletEigenvalue_of_negativeSubspace hΩ hk (by decide : 0 < (2 : ℕ)) hE hfin hneg hdim

end PlanarEigenvalueComparison
