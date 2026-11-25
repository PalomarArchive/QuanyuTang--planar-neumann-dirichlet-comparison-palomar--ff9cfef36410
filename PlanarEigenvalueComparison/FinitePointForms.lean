module

public import PlanarEigenvalueComparison.NegativeFamilies
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Constructions

/-! # Finite point matrices of continuous kernel features -/

@[expose] public noncomputable section

open Set

namespace PlanarEigenvalueComparison

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The sesquilinear form evaluated by the point matrix of a kernel. -/
def pointMatrixForm {J : Type*} [Fintype J] (P : X → X → ℂ) (x : J → X) : SesqForm (J → ℂ) := by
  classical
  exact Matrix.toLinearMapₛₗ₂' ℂ (starRingEnd ℂ) (RingHom.id ℂ) (Matrix.of fun i j => P (x i) (x j))

theorem pointMatrixForm_apply {J : Type*} [Fintype J] (P : X → X → ℂ) (x : J → X) (c d : J → ℂ) :
    pointMatrixForm P x c d = ∑ i, ∑ j, (starRingEnd ℂ) (c i) * (d j * P (x i) (x j)) := by
  classical
  rw [pointMatrixForm, Matrix.toLinearMapₛₗ₂'_apply]
  simp only [RingHom.id_apply, smul_eq_mul, Matrix.of_apply]

theorem pointMatrixForm_eq_pullback {J : Type*} [Fintype J]
    (q : SesqForm E) (u : X → E) (x : J → X) :
    pointMatrixForm (fun a b => q (u a) (u b)) x = pullbackForm q (Fintype.linearCombination ℂ (u ∘ x)) := by
  apply LinearMap.ext
  intro c
  apply LinearMap.ext
  intro d
  rw [pointMatrixForm_apply, pullbackForm_apply, Fintype.linearCombination_apply, Fintype.linearCombination_apply]
  simp only [Function.comp_apply, map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
    map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm]

set_option maxHeartbeats 1850000 in
/-- A negative family in the closed span of kernel features can be
realized on a finite point set. -/
theorem exists_negative_pointMatrix_of_closedSpan {ι : Type*} [Fintype ι] {S : Set X}
    (q : SesqForm E) (hq : Continuous (fun u : E => (q u u).re)) (u : X → E)
    {z : ι → E} (hz : ∀ i, z i ∈ (Submodule.span ℂ (u '' S)).topologicalClosure)
    (hneg : NegativeFamily q z) :
    ∃ (J : Finset S) (V : Submodule ℂ (J → ℂ)),
      Module.Finite ℂ V ∧ NegativeOn (pointMatrixForm (fun a b => q (u a) (u b)) (fun j : J => j.val.val)) V ∧
        Module.finrank ℂ V = Fintype.card ι := by
  classical
  let F : S → E := fun x => u x
  let A := Submodule.span ℂ (Set.range F)
  have hF : Set.range F = u '' S := by
    ext v
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  let U := A.topologicalClosure
  let f : A →ₗ[ℂ] U := Submodule.inclusion A.le_topologicalClosure
  have hd : DenseRange f := by
    apply Metric.denseRange_iff.mpr
    intro x ε hε
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp (show (x : E) ∈ closure (A : Set E) from x.property) ε hε
    refine ⟨⟨y, hy⟩, ?_⟩
    change dist (x : E) y < ε
    simpa only [dist_comm] using hdist
  let Q := pullbackForm q U.subtype
  have hQ : Continuous (fun x : U => (Q x x).re) := hq.comp continuous_subtype_val
  let z' (i : ι) : U := ⟨z i, by
    have h := hz i
    rw [← hF] at h
    exact h⟩
  have hn : NegativeFamily Q z' := by
    intro c hc
    let t := ∑ i, c i • z' i
    change (q (U.subtype t) (U.subtype t)).re < 0
    have ht : U.subtype t = ∑ i, c i • z i := by
      rw [show t = ∑ i, c i • z' i from rfl, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
    rw [ht]
    exact hneg c hc
  obtain ⟨v, hv, hnv⟩ := exists_negativeFamily_of_dense Q hQ hd hn
  let w (i : ι) : E := v i
  have hw (i : ι) : w i ∈ (Finsupp.linearCombination ℂ F).range := by
    rw [Finsupp.range_linearCombination]
    obtain ⟨a, ha⟩ := hv i
    have h : (a : E) = w i := congrArg (fun x : U => (x : E)) ha
    rw [← h]
    exact a.property
  choose zc hzc using hw
  let J : Finset S := Finset.univ.biUnion fun i => (zc i).support
  let d (i : ι) (j : J) : ℂ := zc i j.val
  let L := Fintype.linearCombination ℂ (fun j : J => F j.val)
  have hL (i : ι) : L (d i) = w i := by
    rw [← hzc i]
    change (∑ j : J, zc i j.val • F j.val) = ∑ j ∈ (zc i).support, zc i j • F j
    calc
      _ = ∑ j ∈ J, zc i j • F j := J.sum_coe_sort fun j => zc i j • F j
      _ = _ := by
        symm
        apply Finset.sum_subset (Finset.subset_biUnion_of_mem (fun i => (zc i).support) (Finset.mem_univ i))
        intro x _ hx
        rw [Finsupp.notMem_support_iff.mp hx, zero_smul]
  have hdn : NegativeFamily (pullbackForm q L) d := by
    intro c hc
    let v0 := ∑ i, c i • v i
    have h : (q (U.subtype v0) (U.subtype v0)).re < 0 := hnv c hc
    have he : L (∑ i, c i • d i) = U.subtype v0 := by
      simp only [v0, map_sum, map_smul, hL, w, Submodule.subtype_apply]
    change (q (L (∑ i, c i • d i)) (L (∑ i, c i • d i))).re < 0
    simpa only [he] using h
  obtain ⟨V, hV, hVneg, hVdim⟩ := hdn.exists_negativeSpace
  have hform : pointMatrixForm (fun a b => q (u a) (u b)) (fun j : J => j.val.val) = pullbackForm q L :=
    pointMatrixForm_eq_pullback q u (fun j : J => j.val.val)
  exact ⟨J, V, hV, hform.symm ▸ hVneg, hVdim⟩

end PlanarEigenvalueComparison
