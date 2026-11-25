module

public import PlanarEigenvalueComparison.Resolvent
public import PlanarEigenvalueComparison.HermitianIndex
import Mathlib.Tactic.Ring

/-! # The Dirichlet splitting at a resonant energy -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5
set_option maxHeartbeats 2400000

open TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

private theorem shift_ne_zero {s : ℝ} (hs : 0 ≤ s) : (s : ℂ) + 1 ≠ 0 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (add_pos_of_nonneg_of_pos hs zero_lt_one).ne'

theorem mem_resonantDirichlet_iff (s : ℝ) (hs : 0 ≤ s) (u : H10 Ω) :
    u ∈ resonantEigenspace (formInclusion (H10 Ω)) ((s : ℂ) + 1) ↔
      (u : H1 Ω) ∈ dirichletEigenspace Ω s := by
  let j := formInclusion (H10 Ω)
  let c := (s : ℂ) + 1
  have hc : c ≠ 0 := shift_ne_zero hs
  change u ∈ Module.End.eigenspace (gramOperator j).toLinearMap c⁻¹ ↔
    (u : H1 Ω) ∈ eigenspace (H10 Ω) s
  rw [mem_eigenspace_iff_shiftedGram_eq_zero (V := H10 Ω) s u]
  constructor
  · intro hu
    have hf : gramOperator j u = c⁻¹ • u := Module.End.mem_eigenspace_iff.mp hu
    change u - c • gramOperator j u = 0
    rw [hf, smul_smul, mul_inv_cancel₀ hc, one_smul, sub_self]
  · intro hu
    exact Module.End.mem_eigenspace_iff.mpr (gramOperator_apply_of_shiftedGram_eq_zero hc hu)

/-- The Dirichlet form domain with the resonant eigenspace removed by
orthogonality in the Sobolev Hilbert space. -/
def reducedDirichletSpace (Ω : Opens Point) (s : ℝ) : Submodule ℂ (H1 Ω) :=
  (reducedFormDomain (formInclusion (H10 Ω)) ((s : ℂ) + 1)).map (H10 Ω).subtype

theorem reducedDirichletSpace_le_H10 (Ω : Opens Point) (s : ℝ) : reducedDirichletSpace Ω s ≤ H10 Ω := by
  rintro _ ⟨v, _, rfl⟩
  exact v.property

theorem reducedDirichletSpace_le_orthogonal (s : ℝ) (hs : 0 ≤ s) :
    reducedDirichletSpace Ω s ≤ (dirichletEigenspace Ω s)ᗮ := by
  rintro _ ⟨v, hv, rfl⟩ w hw
  let w' : H10 Ω := ⟨w, hw.1⟩
  have hw' : w' ∈ resonantEigenspace (formInclusion (H10 Ω)) ((s : ℂ) + 1) :=
    (mem_resonantDirichlet_iff s hs w').mpr hw
  exact hv w' hw'

theorem H10_eq_dirichletEigenspace_sup_reduced (s : ℝ) (hs : 0 ≤ s) :
    H10 Ω = dirichletEigenspace Ω s ⊔ reducedDirichletSpace Ω s := by
  let E := resonantEigenspace (formInclusion (H10 Ω)) ((s : ℂ) + 1)
  have he : E.map (H10 Ω).subtype = dirichletEigenspace Ω s := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (mem_resonantDirichlet_iff s hs v).mp hv
    · intro hu
      exact ⟨⟨u, hu.1⟩, (mem_resonantDirichlet_iff s hs ⟨u, hu.1⟩).mpr hu, rfl⟩
  change H10 Ω = dirichletEigenspace Ω s ⊔ Eᗮ.map (H10 Ω).subtype
  rw [← he, ← Submodule.map_sup, E.isCompl_orthogonal.sup_eq_top, Submodule.map_top, Submodule.range_subtype]

theorem disjoint_reducedDirichletSpace_helmholtzSolutions (s : ℝ) (hs : 0 ≤ s) :
    Disjoint (reducedDirichletSpace Ω s) (helmholtzSolutions Ω s) := by
  rw [Submodule.disjoint_def]
  intro u hu hw
  have hd : u ∈ dirichletEigenspace Ω s := ⟨reducedDirichletSpace_le_H10 Ω s hu, hw⟩
  exact inner_self_eq_zero.mp (reducedDirichletSpace_le_orthogonal s hs hu u hd)

private theorem inner_reducedShiftedGram_eq_helmholtz (s : ℝ)
    (u v : reducedFormDomain (formInclusion (H10 Ω)) ((s : ℂ) + 1)) :
    ⟪v, shiftedGram (reducedInclusion (formInclusion (H10 Ω)) ((s : ℂ) + 1)) ((s : ℂ) + 1) u⟫_ℂ =
      helmholtzForm Ω s ((v : H10 Ω) : H1 Ω) ((u : H10 Ω) : H1 Ω) := by
  let j := formInclusion (H10 Ω)
  let c := (s : ℂ) + 1
  have h₁ := inner_shiftedGram (j := reducedInclusion j c) (c := c) v u
  have h₂ := inner_shiftedGram (j := j) (c := c) (v : H10 Ω) (u : H10 Ω)
  exact h₁.trans (h₂.symm.trans (inner_shiftedGram_eq_helmholtz s (v : H10 Ω) (u : H10 Ω)))

private theorem orthogonal_eq_sup_of_reduced_pairing {W : Type*} [AddCommGroup W] [Module ℂ W]
    (q : SesqForm W) (D Y B : Submodule ℂ W) (hB : B = D ⊔ Y)
    (hDY : ∀ d ∈ D, ∀ y ∈ Y, q d y = 0)
    (hsolve : ∀ w : W, ∃ y ∈ Y, ∀ v ∈ Y, q v y = q v w) :
    D.orthogonalBilin q = Y ⊔ B.orthogonalBilin q := by
  have hDB : D ≤ B := le_sup_left.trans hB.ge
  apply le_antisymm
  · intro w hw
    obtain ⟨y, hy, hpy⟩ := hsolve w
    have hres : w - y ∈ B.orthogonalBilin q := by
      intro v hv
      obtain ⟨d, hd, r, hr, rfl⟩ := Submodule.mem_sup.mp (hB ▸ hv)
      have h₁ : q d (w - y) = 0 := by rw [map_sub, hw d hd, hDY d hd y hy, sub_self]
      have h₂ : q r (w - y) = 0 := by rw [map_sub, hpy r hr, sub_self]
      rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
    exact Submodule.mem_sup.mpr ⟨y, hy, w - y, hres, (add_comm y _).trans (sub_add_cancel w y)⟩
  · exact sup_le (fun _ hy d hd => hDY d hd _ hy) (Submodule.orthogonalBilin_le (B := q) hDB)

set_option maxHeartbeats 2600000 in
private theorem exists_reducedDirichlet_pairing (hc : IsCompactOperator (formInclusion (H10 Ω)))
    (s : ℝ) (hs : 0 ≤ s) (w : H1 Ω) :
    ∃ y ∈ reducedDirichletSpace Ω s, ∀ v ∈ reducedDirichletSpace Ω s,
      helmholtzForm Ω s v y = helmholtzForm Ω s v w := by
  let q := helmholtzForm Ω s
  let j := formInclusion (H10 Ω)
  let c := (s : ℂ) + 1
  let Y := reducedFormDomain j c
  let i : Y →L[ℂ] H1 Ω := (H10 Ω).subtypeL.comp Y.subtypeL
  let T := shiftedGram (reducedInclusion j c) c
  have hT : IsUnit T := isUnit_reducedShiftedGram hc (shift_ne_zero hs)
  let z := shiftedGram (H1.value Ω) c w
  have hz (v : H1 Ω) : ⟪v, z⟫_ℂ = q v w := by
    rw [show z = shiftedGram (H1.value Ω) c w from rfl, inner_shiftedGram]
    change ⟪v, w⟫_ℂ - c * mass Ω v w = energy Ω v w - (s : ℂ) * mass Ω v w
    rw [H1.inner_eq_mass_add_energy]
    dsimp [c]
    ring
  let y : Y := Ring.inverse T (i.adjoint z)
  have hy : T y = i.adjoint z := DFunLike.congr_fun (Ring.mul_inverse_cancel T hT) _
  have hpair (v : Y) : q (i v) (i y) = q (i v) w := by
    calc
      _ = ⟪v, T y⟫_ℂ := (inner_reducedShiftedGram_eq_helmholtz s y v).symm
      _ = ⟪v, i.adjoint z⟫_ℂ := congrArg (fun z' : Y => ⟪v, z'⟫_ℂ) hy
      _ = ⟪i v, z⟫_ℂ := i.adjoint_inner_right v z
      _ = _ := hz (i v)
  refine ⟨i y, ⟨(y : H10 Ω), y.property, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hpair ⟨v, hv⟩

/-- At a positive shift, a function orthogonal to the resonant Dirichlet
eigenspace is the sum of a reduced Dirichlet function and a Helmholtz solution. -/
theorem orthogonal_dirichletEigenspace_eq_sup (hc : IsCompactOperator (formInclusion (H10 Ω)))
    (s : ℝ) (hs : 0 ≤ s) :
    (dirichletEigenspace Ω s).orthogonalBilin (helmholtzForm Ω s) =
      reducedDirichletSpace Ω s ⊔ helmholtzSolutions Ω s := by
  change _ = reducedDirichletSpace Ω s ⊔ (H10 Ω).orthogonalBilin (helmholtzForm Ω s)
  refine orthogonal_eq_sup_of_reduced_pairing _ _ _ (H10 Ω)
    (H10_eq_dirichletEigenspace_sup_reduced s hs) ?_ (exists_reducedDirichlet_pairing hc s hs)
  intro d hd y hy
  exact (helmholtzForm_isSymm Ω s).eq_iff.mp (hd.2 y (reducedDirichletSpace_le_H10 Ω s hy))

end PlanarEigenvalueComparison
