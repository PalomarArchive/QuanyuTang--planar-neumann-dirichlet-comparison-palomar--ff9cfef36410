module

public import PlanarEigenvalueComparison.Sobolev
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith

/-! # The weak Dirichlet and Neumann spectra -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

/-- The `L²` mass form of two Sobolev functions. -/
def mass (Ω : Opens Point) : H1 Ω →ₗ⋆[ℂ] H1 Ω →ₗ[ℂ] ℂ :=
  let j := (H1.value Ω).toLinearMap
  ((innerₛₗ ℂ).comp j).compl₂ j

/-- The energy form of the nonnegative Laplacian, given by the `L²` inner
product of the two weak gradients. -/
def energy (Ω : Opens Point) : H1 Ω →ₗ⋆[ℂ] H1 Ω →ₗ[ℂ] ℂ :=
  let j := (H1.gradient Ω).toLinearMap
  ((innerₛₗ ℂ).comp j).compl₂ j

@[simp]
theorem mass_apply {Ω : Opens Point} (u v : H1 Ω) :
    mass Ω u v = ⟪H1.value Ω u, H1.value Ω v⟫_ℂ := rfl

@[simp]
theorem energy_apply {Ω : Opens Point} (u v : H1 Ω) :
    energy Ω u v = ⟪H1.gradient Ω u, H1.gradient Ω v⟫_ℂ := rfl

theorem H1.inner_eq_mass_add_energy {Ω : Opens Point} (u v : H1 Ω) :
    ⟪u, v⟫_ℂ = mass Ω u v + energy Ω u v := rfl

/-- The Helmholtz form `a(u,v) - s ⟪u,v⟫` at real energy `s`. -/
def helmholtzForm (Ω : Opens Point) (s : ℝ) : H1 Ω →ₗ⋆[ℂ] H1 Ω →ₗ[ℂ] ℂ :=
  energy Ω - (s : ℂ) • mass Ω

theorem helmholtzForm_isSymm (Ω : Opens Point) (s : ℝ) : (helmholtzForm Ω s).IsSymm := by
  constructor
  intro u v
  change star (energy Ω u v - (s : ℂ) * mass Ω u v) =
    energy Ω v u - (s : ℂ) * mass Ω v u
  simp [star_sub, star_mul, inner_conj_symm, mul_comm]

/-- The graph of the weak nonnegative Laplacian with form domain `V`.
The equations test against all of `V`. The Dirichlet and Neumann choices
are `H10 Ω` and `⊤`, respectively. -/
def IsLaplacianPair {Ω : Opens Point} (V : Submodule ℂ (H1 Ω)) (u : H1 Ω) (f : L2 Ω) : Prop :=
  u ∈ V ∧ ∀ v ∈ V, energy Ω v u = ⟪H1.value Ω v, f⟫_ℂ

/-- The weak Laplacian determines its image uniquely on either form domain. -/
theorem IsLaplacianPair.unique {Ω : Opens Point} {V : Submodule ℂ (H1 Ω)}
    (hV : H10 Ω ≤ V) {u : H1 Ω} {f g : L2 Ω} (hf : IsLaplacianPair V u f)
    (hg : IsLaplacianPair V u g) : f = g := by
  apply eq_of_inner_realTestValue
  intro φ
  let v := H1.ofTest (complexTest φ)
  have hv : v ∈ V := hV (H1.ofTest_mem_H10 _)
  rw [← value_of_complexTest φ]
  exact (hf.2 v hv).symm.trans (hg.2 v hv)

/-- The `H¹` distributional solutions of `(-Δ - s)u = 0` on `Ω`. -/
def helmholtzSolutions (Ω : Opens Point) (s : ℝ) : Submodule ℂ (H1 Ω) :=
  (H10 Ω).orthogonalBilin (helmholtzForm Ω s)

/-- The eigenspace at energy `s` of the weak Laplacian with form domain `V`. -/
def eigenspace {Ω : Opens Point} (V : Submodule ℂ (H1 Ω)) (s : ℝ) : Submodule ℂ (H1 Ω) :=
  V ⊓ V.orthogonalBilin (helmholtzForm Ω s)

theorem mem_eigenspace_iff {Ω : Opens Point} {V : Submodule ℂ (H1 Ω)} {s : ℝ} {u : H1 Ω} :
    u ∈ eigenspace V s ↔ IsLaplacianPair V u ((s : ℂ) • H1.value Ω u) := by
  change (u ∈ V ∧ ∀ v ∈ V, helmholtzForm Ω s v u = 0) ↔ _
  simp only [IsLaplacianPair, inner_smul_right, helmholtzForm, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, sub_eq_zero, mass_apply]

/-- Every weak Dirichlet or Neumann eigenvalue is nonnegative. -/
theorem nonneg_of_mem_eigenspace {Ω : Opens Point} {V : Submodule ℂ (H1 Ω)} {s : ℝ} {u : H1 Ω}
    (hu : u ∈ eigenspace V s) (hu₀ : u ≠ 0) : 0 ≤ s := by
  obtain ⟨huV, hweak⟩ := mem_eigenspace_iff.mp hu
  have hvalue : H1.value Ω u ≠ 0 := fun h => hu₀ ((H1.value_injective Ω) (by simpa using h))
  have hpositive : 0 < ‖H1.value Ω u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hvalue) _
  have h := congrArg Complex.re (hweak u huV)
  rw [energy_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  change (((‖H1.gradient Ω u‖ : ℝ) : ℂ) ^ 2).re =
    ((s : ℂ) * ((‖H1.value Ω u‖ : ℝ) : ℂ) ^ 2).re at h
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  by_contra! hs
  linarith [sq_nonneg ‖H1.gradient Ω u‖, mul_neg_of_neg_of_pos hs hpositive]

theorem eigenspace_eq_bot_of_neg {Ω : Opens Point} (V : Submodule ℂ (H1 Ω)) {s : ℝ}
    (hs : s < 0) : eigenspace V s = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  by_contra h
  exact hs.not_ge (nonneg_of_mem_eigenspace hu h)

/-- The Dirichlet eigenspace at energy `s`. -/
def dirichletEigenspace (Ω : Opens Point) (s : ℝ) : Submodule ℂ (H1 Ω) := eigenspace (H10 Ω) s

/-- The Neumann eigenspace at energy `s`. -/
def neumannEigenspace (Ω : Opens Point) (s : ℝ) : Submodule ℂ (H1 Ω) := eigenspace ⊤ s

/-- The span of weak eigenspaces whose eigenvalues do not exceed `s`. Its
complex rank counts these eigenvalues with multiplicity in the discrete spectrum. -/
def eigenvalueSubspaceLE {Ω : Opens Point} (V : Submodule ℂ (H1 Ω)) (s : ℝ) :
    Submodule ℂ (H1 Ω) := ⨆ r : Iic s, eigenspace V r

/-- For positive `k`, the `k`-th weak eigenvalue counted with multiplicity. The
threshold is the infimum of levels at which the sum of eigenspaces has rank at least `k`. -/
def orderedEigenvalue {Ω : Opens Point} (V : Submodule ℂ (H1 Ω)) (k : ℕ) : ℝ :=
  sInf {s : ℝ | (k : Cardinal) ≤ Module.rank ℂ (eigenvalueSubspaceLE V s)}

theorem eigenvalueSubspaceLE_eq_bot_of_neg {Ω : Opens Point} (V : Submodule ℂ (H1 Ω))
    {s : ℝ} (hs : s < 0) : eigenvalueSubspaceLE V s = ⊥ := by
  apply le_antisymm _ bot_le
  apply iSup_le
  intro r
  exact (eigenspace_eq_bot_of_neg V (r.property.trans_lt hs)).le

theorem eigenvalueLevels_bddBelow {Ω : Opens Point} (V : Submodule ℂ (H1 Ω)) {k : ℕ} (hk : 1 ≤ k) :
    BddBelow {s : ℝ | (k : Cardinal) ≤ Module.rank ℂ (eigenvalueSubspaceLE V s)} := by
  refine ⟨0, fun s hs => ?_⟩
  change (k : Cardinal) ≤ Module.rank ℂ (eigenvalueSubspaceLE V s) at hs
  by_contra! hneg
  rw [eigenvalueSubspaceLE_eq_bot_of_neg V hneg, rank_bot] at hs
  exact (not_le_of_gt (by exact_mod_cast (zero_lt_one.trans_le hk) : (0 : Cardinal) < k)) hs

/-- A threshold containing at least `k` weak eigenvalues lies at or above the
`k`-th ordered value. -/
theorem orderedEigenvalue_le_of_rank {Ω : Opens Point} {V : Submodule ℂ (H1 Ω)} {k : ℕ} (hk : 1 ≤ k)
    {s : ℝ} (hs : (k : Cardinal) ≤ Module.rank ℂ (eigenvalueSubspaceLE V s)) :
    orderedEigenvalue V k ≤ s := csInf_le (eigenvalueLevels_bddBelow V hk) hs

/-- The Dirichlet eigenvalue with one-based index `k ≥ 1`. -/
def dirichletEigenvalue (Ω : Opens Point) (k : ℕ) : ℝ := orderedEigenvalue (H10 Ω) k

/-- The Neumann eigenvalue with one-based index `k ≥ 1`, including the zero mode. -/
def neumannEigenvalue (Ω : Opens Point) (k : ℕ) : ℝ := orderedEigenvalue (⊤ : Submodule ℂ (H1 Ω)) k

end PlanarEigenvalueComparison
