module

public import PlanarEigenvalueComparison.HermitianIndex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Stability of finite negative families -/

@[expose] public noncomputable section

open Filter Metric Set

namespace PlanarEigenvalueComparison

variable {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A finite family whose whole coefficient form is negative definite. -/
def NegativeFamily (q : SesqForm W) (u : ι → W) : Prop :=
  ∀ c : ι → ℂ, c ≠ 0 → (q (∑ i, c i • u i) (∑ i, c i • u i)).re < 0

private theorem negativeFamily_iff_unit (q : SesqForm W) (u : ι → W) :
    NegativeFamily q u ↔ ∀ c ∈ sphere (0 : ι → ℂ) 1, (q (∑ i, c i • u i) (∑ i, c i • u i)).re < 0 := by
  constructor
  · intro h c hc
    apply h c
    intro he
    simp [he] at hc
  · intro h c hc
    let r : ℂ := ((‖c‖⁻¹ : ℝ) : ℂ)
    let d := r • c
    have hnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hd : d ∈ sphere (0 : ι → ℂ) 1 := by
      rw [mem_sphere, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
        inv_mul_cancel₀ hnorm.ne']
    have he : (∑ i, d i • u i) = r • ∑ i, c i • u i := by
      simp [d, smul_smul, Finset.smul_sum]
    have hn := h d hd
    rw [he, diag_smul_re] at hn
    by_contra! hnonneg
    exact (not_lt_of_ge (mul_nonneg (Complex.normSq_nonneg r) hnonneg)) hn

/-- A finite family remains negative under small perturbations of its vectors. -/
theorem isOpen_negativeFamily (q : SesqForm W) (hq : Continuous (fun x : W => (q x x).re)) :
    IsOpen {u : ι → W | NegativeFamily q u} := by
  let K := sphere (0 : ι → ℂ) 1
  let F (p : (ι → W) × (ι → ℂ)) : W := ∑ i, p.2 i • p.1 i
  have hF : Continuous F := by
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp continuous_snd).smul ((continuous_apply i).comp continuous_fst)
  let O := {p | (q (F p) (F p)).re < 0}
  have hO : IsOpen O := isOpen_lt (hq.comp hF) continuous_const
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  have hsub : {u} ×ˢ K ⊆ O := by
    rintro ⟨v, c⟩ ⟨h₁, h₂⟩
    have hv : v = u := mem_singleton_iff.mp h₁
    subst v
    exact (negativeFamily_iff_unit q u).mp hu c h₂
  obtain ⟨U, V, hU, _, hUu, hVK, hUV⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0 : ι → ℂ) 1) hO hsub
  refine mem_of_superset (hU.mem_nhds (hUu (mem_singleton u))) fun v hv => ?_
  refine (negativeFamily_iff_unit q v).mpr fun c hc => ?_
  have hpair : (v, c) ∈ O := hUV ⟨hv, hVK hc⟩
  exact hpair

theorem exists_negativeFamily_of_dense (q : SesqForm W) (hq : Continuous (fun x : W => (q x x).re))
    {U : Set W} (hdense : Dense U) {u : ι → W} (hu : NegativeFamily q u) :
    ∃ v : ι → W, (∀ i, v i ∈ U) ∧ NegativeFamily q v := by
  have h := dense_pi (univ : Set ι) (s := fun _ => U) (fun _ _ => hdense)
  obtain ⟨v, hv, hv'⟩ := h.exists_mem_open (isOpen_negativeFamily (ι := ι) q hq) ⟨u, hu⟩
  exact ⟨v, fun i => hv i (mem_univ i), hv'⟩

theorem NegativeOn.negativeFamily_of_basis {q : SesqForm W} {E : Submodule ℂ W}
    (hE : NegativeOn q E) (b : Module.Basis ι ℂ E) : NegativeFamily q (fun i => (b i : W)) := by
  classical
  intro c hc
  let x := b.equivFun.symm c
  have hx : x ≠ 0 := fun h => hc (b.equivFun.symm.injective (h.trans b.equivFun.symm.map_zero.symm))
  have he : (x : W) = ∑ i, c i • (b i : W) := by
    rw [show x = ∑ i, c i • b i from b.equivFun_symm_apply c, Submodule.coe_sum]
    simp only [Submodule.coe_smul]
  rw [← he]
  exact hE x x.property (fun h => hx (Subtype.ext h))

theorem NegativeFamily.exists_negativeSpace {q : SesqForm W} {u : ι → W} (hu : NegativeFamily q u) :
    ∃ E : Submodule ℂ W, Module.Finite ℂ E ∧ NegativeOn q E ∧ Module.finrank ℂ E = Fintype.card ι := by
  let F := Fintype.linearCombination ℂ u
  have hF : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    by_contra hne
    have h := hu c hne
    change (q (F c) (F c)).re < 0 at h
    rw [LinearMap.mem_ker.mp hc] at h
    simp at h
  refine ⟨F.range, inferInstance, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩ hc
    exact hu c (fun h => hc (by rw [h, map_zero]))
  · rw [← (LinearEquiv.ofInjective F hF).finrank_eq]
    simp [Module.finrank_pi]

end PlanarEigenvalueComparison
