module

public import PlanarEigenvalueComparison.SpectralCompleteness
public import PlanarEigenvalueComparison.HermitianIndex
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # The negative index of the weak Laplacian forms -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5
set_option maxHeartbeats 1600000

open Set TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point} {V : Submodule ℂ (H1 Ω)}

theorem helmholtzForm_apply_of_eigenvector {r s : ℝ} {u v : H1 Ω}
    (hv : v ∈ eigenspace V r) (hu : u ∈ V) :
    helmholtzForm Ω s u v = ((r : ℂ) - (s : ℂ)) * mass Ω u v := by
  have he := (mem_eigenspace_iff.mp hv).2 u hu
  rw [inner_smul_right] at he
  change energy Ω u v = (r : ℂ) * mass Ω u v at he
  change energy Ω u v - (s : ℂ) * mass Ω u v = _
  rw [he, sub_mul]

theorem mass_eq_zero_of_eigenvalues_ne {r t : ℝ} (hrt : r ≠ t) {u v : H1 Ω}
    (hu : u ∈ eigenspace V r) (hv : v ∈ eigenspace V t) : mass Ω u v = 0 := by
  have h := (helmholtzForm_isSymm Ω r).eq_iff.mp (hu.2 v hv.1)
  rw [helmholtzForm_apply_of_eigenvector hv hu.1] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (fun e => hrt (Complex.ofReal_injective e).symm))

theorem inner_eq_zero_of_eigenvalues_ne {r t : ℝ} (hrt : r ≠ t) {u v : H1 Ω}
    (hu : u ∈ eigenspace V r) (hv : v ∈ eigenspace V t) : ⟪u, v⟫_ℂ = 0 := by
  have hm := mass_eq_zero_of_eigenvalues_ne hrt hu hv
  have he := (mem_eigenspace_iff.mp hv).2 u hu.1
  rw [inner_smul_right] at he
  change energy Ω u v = (t : ℂ) * mass Ω u v at he
  rw [H1.inner_eq_mass_add_energy, he, hm, mul_zero, add_zero]

theorem helmholtzForm_diag_of_eigenvector {r s : ℝ} {u : H1 Ω}
    (hu : u ∈ eigenspace V r) : (helmholtzForm Ω s u u).re = (r - s) * ‖H1.value Ω u‖ ^ 2 := by
  rw [helmholtzForm_apply_of_eigenvector hu hu.1, mass_apply, inner_self_eq_norm_sq_to_K]
  have hcast : (((‖H1.value Ω u‖ : ℝ) : ℂ) ^ 2) = ((‖H1.value Ω u‖ ^ 2 : ℝ) : ℂ) :=
    (Complex.ofReal_pow _ _).symm
  change (((r : ℂ) - (s : ℂ)) * (((‖H1.value Ω u‖ : ℝ) : ℂ) ^ 2)).re = _
  rw [hcast]
  simp only [← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The strictly lower spectral subspace of the form domain. -/
def lowerSpectralSpace (V : Submodule ℂ (H1 Ω)) (s : ℝ) : Submodule ℂ V :=
  ⨆ r : Iio s, (eigenspace V r).comap V.subtype

private def upperSpectralSpace (V : Submodule ℂ (H1 Ω)) (s : ℝ) : Submodule ℂ V :=
  ⨆ r : Ici s, (eigenspace V r).comap V.subtype

theorem lowerSpectralSpace_map_subtype (V : Submodule ℂ (H1 Ω)) (s : ℝ) :
    (lowerSpectralSpace V s).map V.subtype = eigenvalueSubspaceLT V s := by
  rw [lowerSpectralSpace, eigenvalueSubspaceLT, Submodule.map_iSup]
  refine iSup_congr fun r => Submodule.map_comap_eq_self ?_
  rw [Submodule.range_subtype]
  exact inf_le_left

private theorem eigenvalueSubspaceLT_le_LE (V : Submodule ℂ (H1 Ω)) (s : ℝ) :
    eigenvalueSubspaceLT V s ≤ eigenvalueSubspaceLE V s :=
  iSup_le fun r : Iio s => le_iSup_of_le (⟨r.val, r.property.le⟩ : Iic s) le_rfl

theorem finite_eigenvalueSubspaceLT [CompleteSpace V] (hc : IsCompactOperator (formInclusion V))
    (s : ℝ) : Module.Finite ℂ (eigenvalueSubspaceLT V s) := by
  let _ : Module.Finite ℂ (eigenvalueSubspaceLE V s) := finite_eigenvalueSubspaceLE hc s
  exact Submodule.finiteDimensional_of_le (eigenvalueSubspaceLT_le_LE V s)

theorem eigenvalueSubspaceLE_eq_sup (V : Submodule ℂ (H1 Ω)) (s : ℝ) :
    eigenvalueSubspaceLE V s = eigenvalueSubspaceLT V s ⊔ eigenspace V s := by
  apply le_antisymm
  · apply iSup_le
    intro r
    rcases lt_or_eq_of_le r.property with hr | hr
    · exact (le_iSup (fun t : Iio s => eigenspace V t) ⟨r.val, hr⟩).trans le_sup_left
    · rw [hr]
      exact le_sup_right
  · exact sup_le (eigenvalueSubspaceLT_le_LE V s) (le_iSup (fun t : Iic s => eigenspace V t) ⟨s, le_rfl⟩)

set_option maxHeartbeats 950000 in
theorem finrank_eigenvalueSubspaceLE [CompleteSpace V] (hc : IsCompactOperator (formInclusion V))
    (s : ℝ) : Module.finrank ℂ (eigenvalueSubspaceLE V s) =
      Module.finrank ℂ (eigenvalueSubspaceLT V s) + Module.finrank ℂ (eigenspace V s) := by
  let L := eigenvalueSubspaceLT V s
  let D := eigenspace V s
  let _ : Module.Finite ℂ L := finite_eigenvalueSubspaceLT hc s
  let _ : Module.Finite ℂ D := finite_weakEigenspace hc s
  have horth : D ≤ Lᗮ := by
    change eigenspace V s ≤ (⨆ t : Iio s, eigenspace V t)ᗮ
    rw [← Submodule.iInf_orthogonal]
    refine le_iInf fun t => ?_
    intro u hu v hv
    exact inner_eq_zero_of_eigenvalues_ne (V := V) t.property.ne hv hu
  have hd : Disjoint L D := by
    rw [Submodule.disjoint_def]
    intro u huL huD
    exact inner_self_eq_zero.mp (horth huD u huL)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq L D
  rwa [← eigenvalueSubspaceLE_eq_sup V s, hd.eq_bot, finrank_bot, add_zero] at hsum

theorem finite_lowerSpectralSpace [CompleteSpace V] (hc : IsCompactOperator (formInclusion V))
    (s : ℝ) : Module.Finite ℂ (lowerSpectralSpace V s) := by
  let _ : Module.Finite ℂ (eigenvalueSubspaceLT V s) := finite_eigenvalueSubspaceLT hc s
  let e : lowerSpectralSpace V s ≃ₗ[ℂ] eigenvalueSubspaceLT V s := by
    rw [← lowerSpectralSpace_map_subtype]
    exact Submodule.equivMapOfInjective V.subtype Subtype.coe_injective (lowerSpectralSpace V s)
  exact Module.Finite.of_injective e.toLinearMap e.injective

private theorem pullbackForm_sum_spectral {ι : Type*} (r : ι → ℝ) (hr : Function.Injective r)
    (s : ℝ) (u : ι → V) (hu : ∀ i, (u i : H1 Ω) ∈ eigenspace V (r i)) (S : Finset ι) :
    ((pullbackForm (helmholtzForm Ω s) V.subtype) (∑ i ∈ S, u i) (∑ i ∈ S, u i)).re =
      ∑ i ∈ S, (r i - s) * ‖H1.value Ω (u i)‖ ^ 2 := by
  rw [diag_sum_of_pairwise_orthogonal (q := pullbackForm (helmholtzForm Ω s) V.subtype)
    S u (fun i _ j _ hij => ?_)]
  · rw [show (∑ i ∈ S, pullbackForm (helmholtzForm Ω s) V.subtype (u i) (u i)).re =
        ∑ i ∈ S, (pullbackForm (helmholtzForm Ω s) V.subtype (u i) (u i)).re from map_sum Complex.reCLM _ _]
    exact Finset.sum_congr rfl fun i _ => helmholtzForm_diag_of_eigenvector (s := s) (hu i)
  · rw [pullbackForm_apply]
    change helmholtzForm Ω s (u i : H1 Ω) (u j : H1 Ω) = 0
    rw [helmholtzForm_apply_of_eigenvector (hu j) (u i).property,
      mass_eq_zero_of_eigenvalues_ne (fun h => hij (hr h)) (hu i) (hu j), mul_zero]

theorem negativeOn_lowerSpectralSpace (V : Submodule ℂ (H1 Ω)) (s : ℝ) :
    NegativeOn (pullbackForm (helmholtzForm Ω s) V.subtype) (lowerSpectralSpace V s) := by
  classical
  intro x hx hx₀
  obtain ⟨u, hu, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp
    (fun r : Iio s => (eigenspace V r).comap V.subtype) x).mp hx
  have hneg : ∀ i ∈ u.support, ((i : ℝ) - s) * ‖H1.value Ω (u i)‖ ^ 2 < 0 := by
    intro i hi
    have hval : H1.value Ω (u i) ≠ 0 := fun h => (Finsupp.mem_support_iff.mp hi)
      (Subtype.ext ((H1.value_injective Ω) (by simpa using h)))
    exact mul_neg_of_neg_of_pos (sub_neg.mpr i.property) (pow_pos (norm_pos_iff.mpr hval) 2)
  change ((pullbackForm (helmholtzForm Ω s) V.subtype) (∑ i ∈ u.support, u i) (∑ i ∈ u.support, u i)).re < 0
  rw [pullbackForm_sum_spectral (V := V) (fun i : Iio s => i.val) Subtype.coe_injective s u hu]
  have hne : u.support.Nonempty := by
    contrapose! hx₀
    simp [Finsupp.sum, hx₀]
  exact Finset.sum_neg hneg hne

private theorem nonnegativeOn_upperSpectralSpace (V : Submodule ℂ (H1 Ω)) (s : ℝ) :
    NonnegativeOn (pullbackForm (helmholtzForm Ω s) V.subtype) (upperSpectralSpace V s) := by
  classical
  intro x hx
  obtain ⟨u, hu, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp
    (fun r : Ici s => (eigenspace V r).comap V.subtype) x).mp hx
  change 0 ≤ ((pullbackForm (helmholtzForm Ω s) V.subtype) (∑ i ∈ u.support, u i) (∑ i ∈ u.support, u i)).re
  rw [pullbackForm_sum_spectral (V := V) (fun i : Ici s => i.val) Subtype.coe_injective s u hu]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr i.property) (sq_nonneg _)

private theorem upperSpectralSpace_le_orthogonal (V : Submodule ℂ (H1 Ω)) (s : ℝ) :
    upperSpectralSpace V s ≤ (lowerSpectralSpace V s)ᗮ := by
  rw [upperSpectralSpace, lowerSpectralSpace, ← Submodule.iInf_orthogonal]
  refine iSup_le fun r : Ici s => le_iInf fun t : Iio s => ?_
  intro x hx y hy
  change ⟪(y : H1 Ω), (x : H1 Ω)⟫_ℂ = 0
  exact inner_eq_zero_of_eigenvalues_ne (V := V) (ne_of_lt (t.property.trans_le r.property)) hy hx

private theorem hasNegativeIndex_of_dense_orthogonal_summands {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (q : SesqForm W) (L R : Submodule ℂ W) [Module.Finite ℂ L]
    (hR : R ≤ Lᗮ) (hDense : Dense ((L ⊔ R : Submodule ℂ W) : Set W))
    (hcont : Continuous fun x : W => (q x x).re) (hL : NegativeOn q L) (hR' : NonnegativeOn q R) :
    HasNegativeIndex q ⊤ (Module.finrank ℂ L) := by
  let P := Lᗮ.starProjection
  have hPzero {x : W} (hx : x ∈ L) : P x = 0 :=
    (Lᗮ.starProjection_apply_eq_zero_iff).mpr (L.le_orthogonal_orthogonal hx)
  have hPself {x : W} (hx : x ∈ Lᗮ) : P x = x := Submodule.starProjection_eq_self_iff.mpr hx
  have hP (x : W) (hx : x ∈ L ⊔ R) : P x ∈ R := by
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
    have he : P x = v := calc
      P x = P (u + v) := congrArg (fun w : W => P w) huv.symm
      _ = P u + P v := P.map_add u v
      _ = v := by rw [hPzero hu, hPself (hR hv), zero_add]
    exact he.symm ▸ hv
  have hnonneg : NonnegativeOn q Lᗮ := by
    intro x hx
    have hclosed : IsClosed {u : W | 0 ≤ (q (P u) (P u)).re} :=
      isClosed_le continuous_const (hcont.comp P.continuous)
    have hy : x ∈ {u : W | 0 ≤ (q (P u) (P u)).re} :=
      closure_minimal (fun y hy => hR' (P y) (hP y hy)) hclosed (hDense x)
    change 0 ≤ (q (P x) (P x)).re at hy
    exact hy.trans_eq (congrArg (fun u : W => (q u u).re) (hPself hx))
  exact hasNegativeIndex_of_isCompl L.isCompl_orthogonal hL hnonneg

set_option maxHeartbeats 2300000 in
/-- The shifted form has one negative dimension per spectral entry strictly
below the shift, including multiplicities. -/
theorem hasNegativeIndex_helmholtzForm [CompleteSpace V] (hc : IsCompactOperator (formInclusion V))
    (s : ℝ) : HasNegativeIndex (pullbackForm (helmholtzForm Ω s) V.subtype) ⊤
      (Module.finrank ℂ (eigenvalueSubspaceLT V s)) := by
  let L := lowerSpectralSpace V s
  let R := upperSpectralSpace V s
  let _ : Module.Finite ℂ L := finite_lowerSpectralSpace hc s
  have hR : R ≤ Lᗮ := upperSpectralSpace_le_orthogonal V s
  have hDense : Dense ((L ⊔ R : Submodule ℂ V) : Set V) := by
    apply (dense_iSup_weakEigenspaces hc).mono
    change (⨆ r : ℝ, (eigenspace V r).comap V.subtype) ≤ L ⊔ R
    refine iSup_le fun r => ?_
    rcases lt_or_ge r s with h | h
    · exact (le_iSup (fun r : Iio s => (eigenspace V r).comap V.subtype) ⟨r, h⟩).trans le_sup_left
    · exact (le_iSup (fun r : Ici s => (eigenspace V r).comap V.subtype) ⟨r, h⟩).trans le_sup_right
  let q := pullbackForm (helmholtzForm Ω s) V.subtype
  have hcont : Continuous fun x : V => (q x x).re := by
    have he (x : V) : q x x = ⟪x, shiftedGram (formInclusion V) ((s : ℂ) + 1) x⟫_ℂ :=
      (inner_shiftedGram_eq_helmholtz s x x).symm
    simp_rw [he]
    exact Complex.continuous_re.comp (continuous_id.inner (ContinuousLinearMap.continuous _))
  have hindex := hasNegativeIndex_of_dense_orthogonal_summands q L R hR hDense hcont
    (negativeOn_lowerSpectralSpace V s) (nonnegativeOn_upperSpectralSpace V s)
  let e : L ≃ₗ[ℂ] eigenvalueSubspaceLT V s := by
    rw [← lowerSpectralSpace_map_subtype]
    exact Submodule.equivMapOfInjective V.subtype Subtype.coe_injective L
  exact e.finrank_eq ▸ hindex

end PlanarEigenvalueComparison
