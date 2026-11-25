module

public import PlanarEigenvalueComparison.HermitianIndex
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Hyperbolic partners of an isotropic subspace -/

@[expose] public noncomputable section

open Module
open scoped BigOperators

namespace PlanarEigenvalueComparison

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem surjective_pairing_of_disjoint_radical {q : SesqForm V} (hq : q.IsSymm)
    {D : Submodule ℂ V} (hD : Disjoint D (radical q)) (d : Basis ι ℂ D) :
    Function.Surjective (LinearMap.pi fun i => q (d i : V)) := by
  let F : V →ₗ[ℂ] (ι → ℂ) := LinearMap.pi fun i => q (d i : V)
  change Function.Surjective F
  by_contra hF
  have hproper : LinearMap.range F < ⊤ :=
    lt_top_iff_ne_top.mpr fun h => hF (LinearMap.range_eq_top.mp h)
  obtain ⟨ℓ, hℓ, hAnn⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hproper inferInstance
  let b := Pi.basisFun ℂ ι
  let c (i : ι) := ℓ (b i)
  let u : D := ∑ i, (star (c i)) • d i
  have hcoeffs (x : V) : ℓ (F x) = ∑ i, (F x) i * c i := by
    have hrep : ∑ i, (F x i) • b i = F x := b.sum_repr (F x)
    calc
      _ = ℓ (∑ i, (F x i) • b i) := congrArg ℓ hrep.symm
      _ = _ := by simp [c, smul_eq_mul]
  have hqℓ (x : V) : q (u : V) x = ℓ (F x) := by
    rw [hcoeffs]
    simp only [u, Submodule.coe_sum, Submodule.coe_smul, LinearMap.map_sum₂, LinearMap.map_smulₛₗ₂,
      starRingEnd_apply, star_star, smul_eq_mul, F, LinearMap.pi_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hℓF (x : V) : ℓ (F x) = 0 := by
    have hx : ℓ (F x) ∈ (LinearMap.range F).map ℓ :=
      Submodule.mem_map_of_mem (LinearMap.mem_range_self F x)
    rw [hAnn] at hx
    simpa using hx
  have huRad : (u : V) ∈ radical q :=
    mem_radical.mpr fun x => hq.eq_iff.mp ((hqℓ x).trans (hℓF x))
  have hu : u = 0 := Subtype.ext (Submodule.disjoint_def.mp hD (u : V) u.property huRad)
  have hcz (i : ι) : c i = 0 := by
    have hj := (Fintype.linearIndependent_iff.mp d.linearIndependent) (fun i => star (c i)) hu i
    simpa using (congrArg star hj)
  apply hℓ
  exact b.ext fun i => by simp [← show c i = ℓ (b i) from rfl, hcz i]

/-- A basis of a finite isotropic subspace disjoint from the radical admits
partners with identity cross-pairings and zero pairings among the partners. -/
theorem exists_hyperbolic_partners {q : SesqForm V} (hq : q.IsSymm)
    {D : Submodule ℂ V} (hD : Disjoint D (radical q))
    (hiso : ∀ x ∈ D, ∀ y ∈ D, q x y = 0) (d : Basis ι ℂ D) :
    ∃ v : ι → V, (∀ i j, q (d i : V) (v j) = if i = j then 1 else 0) ∧
      ∀ i j, q (v i) (v j) = 0 := by
  classical
  have hs := surjective_pairing_of_disjoint_radical hq hD d
  choose w hw using fun j : ι => hs (Pi.single j (1 : ℂ))
  have hpair (i j : ι) : q (d i : V) (w j) = if i = j then 1 else 0 := by
    have hi := congrFun (hw j) i
    simpa [Pi.single_apply, eq_comm] using hi
  have hpair' (i j : ι) : q (w i) (d j : V) = if i = j then 1 else 0 := by
    rw [← hq.eq, hpair j i]
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]
  let a (j : ι) : D := ∑ k, q (w k) (w j) • d k
  let v (j : ι) := w j - (2 : ℂ)⁻¹ • (a j : V)
  have hwa (i j : ι) : q (w i) (a j : V) = q (w i) (w j) := by
    simp only [a, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul, hpair']
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  have haw (i j : ι) : q (a i : V) (w j) = q (w i) (w j) := by rw [← hq.eq, hwa, hq.eq]
  have hhalf : (starRingEnd ℂ) ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [map_inv₀]
    congr 1
    simpa only [Complex.ofReal_ofNat] using Complex.conj_ofReal (2 : ℝ)
  refine ⟨v, fun i j => ?_, fun i j => ?_⟩
  · simp [v, hpair, hiso (d i : V) (d i).property (a j : V) (a j).property]
  · simp only [v, map_sub, LinearMap.sub_apply, LinearMap.map_smulₛₗ₂,
      map_smul, hhalf, smul_eq_mul, hwa, haw, hiso (a i : V) (a i).property (a j : V) (a j).property]
    ring

end PlanarEigenvalueComparison
