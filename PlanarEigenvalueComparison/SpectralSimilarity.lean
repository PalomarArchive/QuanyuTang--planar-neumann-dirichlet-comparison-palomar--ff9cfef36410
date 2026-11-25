module

public import PlanarEigenvalueComparison.SobolevSimilarity
public import PlanarEigenvalueComparison.SimilarityEnergy
public import PlanarEigenvalueComparison.SpectralIndex
public import NeumannProduct.BallDomain
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Transport of weak eigenspaces and negative directions under similarities -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Metric Set TopologicalSpace

namespace PlanarEigenvalueComparison

variable (S : NeumannProduct.Similarity 2) (Ω : Opens Point)

theorem admissible_similarity_image (hΩ : IsAdmissible Ω) : IsAdmissible (S.imageDomain Ω : Set Point) :=
  S.isBoundedLipschitzDomain_imageDomain Ω hΩ

set_option maxHeartbeats 1450000 in
theorem helmholtzForm_similarityPullbackH1 (s : ℝ) (v u : H1 (S.imageDomain Ω)) :
    helmholtzForm Ω (S.scale ^ 2 * s) (similarityPullbackH1 S Ω v) (similarityPullbackH1 S Ω u) =
      helmholtzForm (S.imageDomain Ω) s v u := by
  change energy Ω _ _ - ((S.scale ^ 2 * s : ℝ) : ℂ) * mass Ω _ _ =
    energy (S.imageDomain Ω) v u - (s : ℂ) * mass (S.imageDomain Ω) v u
  rw [energy_similarityPullbackH1, mass_similarityPullbackH1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  have he : (S.scale ^ 2 * s) * (S.scale ^ 2)⁻¹ = s := by
    rw [mul_comm (S.scale ^ 2) s, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ S.scale_pos.ne'), mul_one]
  rw [he]

theorem mem_eigenspace_similarityPullbackH1 {V : Submodule ℂ (H1 Ω)}
    {W : Submodule ℂ (H1 (S.imageDomain Ω))}
    (hW : ∀ u : H1 (S.imageDomain Ω), similarityPullbackH1 S Ω u ∈ V ↔ u ∈ W)
    {s : ℝ} {u : H1 (S.imageDomain Ω)} :
    similarityPullbackH1 S Ω u ∈ eigenspace V (S.scale ^ 2 * s) ↔ u ∈ eigenspace W s := by
  constructor
  · intro h
    refine ⟨(hW u).mp h.1, fun v hv => ?_⟩
    rw [← helmholtzForm_similarityPullbackH1 S Ω s]
    exact h.2 _ ((hW v).mpr hv)
  · intro h
    refine ⟨(hW u).mpr h.1, ?_⟩
    intro v hv
    obtain ⟨v', rfl⟩ := similarityPullbackH1_surjective S Ω v
    rw [helmholtzForm_similarityPullbackH1 S Ω s]
    exact h.2 v' ((hW v').mp hv)

theorem mem_dirichletEigenspace_similarityPullbackH1 {s : ℝ} {u : H1 (S.imageDomain Ω)} :
    similarityPullbackH1 S Ω u ∈ dirichletEigenspace Ω (S.scale ^ 2 * s) ↔
      u ∈ dirichletEigenspace (S.imageDomain Ω) s :=
  mem_eigenspace_similarityPullbackH1 S Ω (fun _ => similarityPullbackH1_mem_H10_iff S Ω)

theorem mem_neumannEigenspace_similarityPullbackH1 {s : ℝ} {u : H1 (S.imageDomain Ω)} :
    similarityPullbackH1 S Ω u ∈ neumannEigenspace Ω (S.scale ^ 2 * s) ↔
      u ∈ neumannEigenspace (S.imageDomain Ω) s :=
  mem_eigenspace_similarityPullbackH1 S Ω (fun _ => iff_of_true Submodule.mem_top Submodule.mem_top)

theorem mem_helmholtzSolutions_similarityPullbackH1 {s : ℝ} {u : H1 (S.imageDomain Ω)} :
    similarityPullbackH1 S Ω u ∈ helmholtzSolutions Ω (S.scale ^ 2 * s) ↔
      u ∈ helmholtzSolutions (S.imageDomain Ω) s := by
  constructor
  · intro h v hv
    rw [← helmholtzForm_similarityPullbackH1 S Ω s]
    exact h _ (similarityPullbackH1_mem_H10 S Ω hv)
  · intro h v hv
    obtain ⟨v', rfl⟩ := similarityPullbackH1_surjective S Ω v
    rw [helmholtzForm_similarityPullbackH1 S Ω s]
    exact h _ ((similarityPullbackH1_mem_H10_iff S Ω).mp hv)

theorem exists_negativeSubspace_similarityPullbackH1 {s : ℝ} {r : ℕ}
    (h : ∃ V : Submodule ℂ (H1 (S.imageDomain Ω)), Module.Finite ℂ V ∧
      V ≤ helmholtzSolutions (S.imageDomain Ω) s ∧ NegativeOn (helmholtzForm (S.imageDomain Ω) s) V ∧
      Module.finrank ℂ V = r) :
    ∃ V : Submodule ℂ (H1 Ω), Module.Finite ℂ V ∧ V ≤ helmholtzSolutions Ω (S.scale ^ 2 * s) ∧
      NegativeOn (helmholtzForm Ω (S.scale ^ 2 * s)) V ∧ Module.finrank ℂ V = r := by
  obtain ⟨V, hV, hsol, hneg, hdim⟩ := h
  let P := (similarityPullbackH1 S Ω).toLinearMap
  let e := V.equivMapOfInjective P (similarityPullbackH1_injective S Ω)
  refine ⟨V.map P, Module.Finite.equiv e, ?_, ?_, e.finrank_eq.symm.trans hdim⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (mem_helmholtzSolutions_similarityPullbackH1 S Ω).mpr (hsol hu)
  · rintro _ ⟨u, hu, rfl⟩ hne
    rw [show helmholtzForm Ω (S.scale ^ 2 * s) (P u) (P u) = _ from helmholtzForm_similarityPullbackH1 S Ω s u u]
    exact hneg u hu (fun h => hne (by rw [h, map_zero]))

variable {Ω}

theorem isAdmissible_ball (p : Point) {R : ℝ} (hR : 0 < R) : IsAdmissible (ball p R) :=
  NeumannProduct.isBoundedLipschitzDomain_ball (n := 2) (by decide) p hR

theorem countable_dirichlet_energies (hΩ : IsAdmissible Ω) :
    {s : ℝ | dirichletEigenspace Ω s ≠ ⊥}.Countable := by
  let X (n : ℕ) : Set ℝ := {s | s ≤ n ∧ dirichletEigenspace Ω s ≠ ⊥}
  have hX (n : ℕ) : (X n).Countable := (finite_weak_eigenvalues_le
    (H10.isCompactOperator_value Ω hΩ.2.2.1 hΩ.2.2.2) (n : ℝ)).countable
  refine (Set.countable_iUnion hX).mono ?_
  intro s hs
  obtain ⟨n, hn⟩ := exists_nat_ge s
  exact mem_iUnion.mpr ⟨n, hn, hs⟩

set_option maxHeartbeats 1900000 in
/-- Choose an ambient ball containing any bounded planar set whose
Dirichlet spectrum avoids the specified positive energy. -/
theorem exists_nonresonant_ambient_ball {A : Set Point} (hA : Bornology.IsBounded A) {s : ℝ} (hs : 0 < s) :
    ∃ (M : Opens Point), IsAdmissible M ∧ A ⊆ (M : Set Point) ∧ dirichletEigenspace M s = ⊥ := by
  obtain ⟨R, hR, hAR⟩ := hA.subset_ball_lt 0 (0 : Point)
  let U : Opens Point := ⟨ball (0 : Point) 1, isOpen_ball⟩
  have hU := isAdmissible_ball (0 : Point) zero_lt_one
  let E := {t : ℝ | dirichletEigenspace U t ≠ ⊥}
  have hE := countable_dirichlet_energies (Ω := U) hU
  let I : Set ℝ := Ioi (s * R ^ 2)
  obtain ⟨a, ha, haE⟩ : ∃ a ∈ I, a ∉ E := by
    by_contra! h
    have hcard := Cardinal.le_aleph0_iff_set_countable.mpr (hE.mono h : I.Countable)
    change Cardinal.mk ↥(Ioi (s * R ^ 2)) ≤ Cardinal.aleph0 at hcard
    rw [Cardinal.mk_Ioi_real] at hcard
    exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hcard
  have ha₀ : 0 < a := (mul_pos hs (pow_pos hR 2)).trans ha
  let r := Real.sqrt (a / s)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos ha₀ hs)
  have hra : r ^ 2 * s = a := by rw [Real.sq_sqrt (div_nonneg ha₀.le hs.le), div_mul_cancel₀ _ hs.ne']
  have hRr : R < r := by
    apply (sq_lt_sq₀ hR.le hr.le).mp
    apply (mul_lt_mul_iff_of_pos_right hs).mp
    rw [hra, mul_comm (R ^ 2) s]
    exact ha
  let S : NeumannProduct.Similarity 2 := ⟨LinearIsometryEquiv.refl ℝ Point, r, hr, 0⟩
  let M := S.imageDomain U
  have hMset : (M : Set Point) = ball (0 : Point) r := by
    change S.homeomorph '' ball (0 : Point) 1 = _
    simpa [S, NeumannProduct.Similarity.homeomorph_apply] using S.image_ball (0 : Point) 1
  refine ⟨M, admissible_similarity_image S U hU, fun x hx => hMset ▸ ball_subset_ball hRr.le (hAR hx), ?_⟩
  by_contra hn
  obtain ⟨u, hu, hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hPu := (mem_dirichletEigenspace_similarityPullbackH1 S U).mpr hu
  change similarityPullbackH1 S U u ∈ dirichletEigenspace U (r ^ 2 * s) at hPu
  rw [hra] at hPu
  apply haE
  intro hbot
  have hz := (dirichletEigenspace U a).eq_bot_iff.mp hbot _ hPu
  exact hu₀ (similarityPullbackH1_injective S U (by simpa only [map_zero] using hz))

end PlanarEigenvalueComparison
