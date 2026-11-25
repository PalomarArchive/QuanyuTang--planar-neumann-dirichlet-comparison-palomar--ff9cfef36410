module

public import PlanarEigenvalueComparison.GluedWaveEnergy
public import PlanarEigenvalueComparison.AmbientHelmholtz
public import PlanarEigenvalueComparison.HermitianIndex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # Gluing the Helmholtz solutions to the prescribed component waves -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 6

open Set TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω M : Opens Point}
variable [Fintype (exteriorComponents (Ω : Set Point))]

variable (hΩ : IsAdmissible Ω) (hΩM : Ω ≤ M) (hb : Bornology.IsBounded (M : Set Point))
variable (χ : ComponentCutoffs (Ω : Set Point)) (outer : exteriorComponents (Ω : Set Point))

/-- A Helmholtz solution with each component trace identified by a smooth lift. -/
structure BoundaryWave (s : ℝ) (K : Point) where
  field : H1 Ω
  coefficient : exteriorComponents (Ω : Set Point) → ℂ
  trace : field - componentWaveLiftH1 χ outer coefficient K hΩ.2.2.1 ∈ H10 Ω
  solution : field ∈ helmholtzSolutions Ω s

variable {hΩ χ outer} {s : ℝ} {K L : Point}

/-- The smooth global lift corrected by the zero extension of the trace-zero remainder. -/
def BoundaryWave.glued (w : BoundaryWave hΩ χ outer s K) : H1 M :=
  componentWaveLiftH1 χ outer w.coefficient K hb +
    (extendH10 hΩM ⟨w.field - componentWaveLiftH1 χ outer w.coefficient K hΩ.2.2.1, w.trace⟩ : H1 M)

theorem BoundaryWave.restrict_glued (w : BoundaryWave hΩ χ outer s K) :
    restrictH1 hΩM (w.glued hΩM hb) = w.field := by
  rw [BoundaryWave.glued, map_add, restrictH1_componentWaveLiftH1, restrictH1_extendH10]
  exact add_sub_cancel _ _

theorem BoundaryWave.exterior_restrict_glued (w : BoundaryWave hΩ χ outer s K) :
    restrictH1 (exteriorWithin_le Ω M) (w.glued hΩM hb) = exteriorComponentWave χ outer hb w.coefficient K := by
  have hdis : Disjoint (Ω : Set Point) (exteriorWithin Ω M : Set Point) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (show x ∈ exterior (Ω : Set Point) from hy.2) (subset_closure hx)
  rw [BoundaryWave.glued, map_add, restrictH1_extendH10_eq_zero_of_disjoint hΩM _ hdis, add_zero]
  rfl

theorem BoundaryWave.glued_sub_planeWave_mem_H10
    (hinside : exterior (outer : Set Point) ⊆ (M : Set Point)) (w : BoundaryWave hΩ χ outer s K)
    (hw : w.coefficient outer = 1) : w.glued hΩM hb - planeWaveH1 hb K ∈ H10 M := by
  unfold BoundaryWave.glued
  rw [add_sub_right_comm]
  apply Submodule.add_mem
  · simpa [hw] using componentWaveLiftH1_sub_outer_mem_H10 χ outer w.coefficient K hb hinside
  · exact (extendH10 hΩM ⟨_, w.trace⟩).property

/-- The normalized correction relative to the ambient Dirichlet solution. -/
def BoundaryWave.correction (hinside : exterior (outer : Set Point) ⊆ (M : Set Point))
    (w : BoundaryWave hΩ χ outer s K) (hw : w.coefficient outer = 1) : H10 M :=
  (((‖K‖ ^ 2 - s : ℝ) : ℂ)⁻¹) •
    ⟨w.glued hΩM hb - ambientPlaneSolution hb s K, by
      have he : w.glued hΩM hb - ambientPlaneSolution hb s K =
          (w.glued hΩM hb - planeWaveH1 hb K) - (ambientPlaneSolution hb s K - planeWaveH1 hb K) := by abel
      rw [he]
      exact Submodule.sub_mem _ (w.glued_sub_planeWave_mem_H10 hΩM hb hinside hw)
        (ambientPlaneSolution_sub_planeWaveH1 hb s K)⟩

theorem BoundaryWave.correction_eq (hinside : exterior (outer : Set Point) ⊆ (M : Set Point))
    (w : BoundaryWave hΩ χ outer s K) (hw : w.coefficient outer = 1) :
    (w.correction hΩM hb hinside hw : H1 M) =
      (((‖K‖ ^ 2 - s : ℝ) : ℂ)⁻¹) • (w.glued hΩM hb - ambientPlaneSolution hb s K) := by
  simp only [BoundaryWave.correction, Submodule.coe_smul, Subtype.coe_mk]

set_option maxHeartbeats 1600000 in
theorem BoundaryWave.correction_orthogonal
    (hinside : exterior (outer : Set Point) ⊆ (M : Set Point))
    (hc : IsCompactOperator (formInclusion (H10 M))) (hs : dirichletEigenspace M s = ⊥)
    (w : BoundaryWave hΩ χ outer s K) (hw : w.coefficient outer = 1) :
    w.correction hΩM hb hinside hw ∈
      (extendH10 hΩM).range.orthogonalBilin (pullbackForm (helmholtzForm M s) (H10 M).subtype) := by
  rintro _ ⟨v, rfl⟩
  rw [pullbackForm_apply]
  change helmholtzForm M s (extendH10 hΩM v : H1 M) (w.correction hΩM hb hinside hw : H1 M) = 0
  have h₁ : helmholtzForm M s (extendH10 hΩM v : H1 M) (w.glued hΩM hb) = 0 := by
    rw [helmholtzForm_extendH10_left, w.restrict_glued]
    exact w.solution _ v.property
  have h₂ := ambientPlaneSolution_mem_helmholtzSolutions hb hc hs K _ (extendH10 hΩM v).property
  rw [w.correction_eq, map_smul, map_sub, h₁, h₂, sub_self, smul_zero]

set_option maxHeartbeats 2100000 in
theorem BoundaryWave.glued_energy
    (hinside : exterior (outer : Set Point) ⊆ (M : Set Point))
    (hCb : ∀ C : exteriorComponents (Ω : Set Point), C ≠ outer → Bornology.IsBounded (C : Set Point))
    (hc : IsCompactOperator (formInclusion (H10 M))) (hs : dirichletEigenspace M s = ⊥)
    (u : BoundaryWave hΩ χ outer s K) (v : BoundaryWave hΩ χ outer s L)
    (hu : u.coefficient outer = 1) (hv : v.coefficient outer = 1)
    (hK : ‖K‖ ^ 2 ≠ s) (hL : ‖L‖ ^ 2 ≠ s) :
    let dK : ℂ := ((‖K‖ ^ 2 - s : ℝ) : ℂ)
    let dL : ℂ := ((‖L‖ ^ 2 - s : ℝ) : ℂ)
    let W := componentWaveOverlap χ outer hb u.coefficient v.coefficient K L
    let R := ⟪H1.value M (planeWaveH1 hb K), dirichletResolventOnValues M s (H1.value M (planeWaveH1 hb L))⟫_ℂ
    dK * dL * helmholtzForm M s (u.correction hΩM hb hinside hu : H1 M) (v.correction hΩM hb hinside hv : H1 M) =
      helmholtzForm Ω s u.field v.field - ((⟪K, L⟫_ℝ - s : ℝ) : ℂ) * W + dK * dL * R := by
  dsimp only
  let q := helmholtzForm M s
  let Uk := u.glued hΩM hb
  let Ul := v.glued hΩM hb
  let Vk := ambientPlaneSolution hb s K
  let Vl := ambientPlaneSolution hb s L
  have hUk : Uk - Vk ∈ H10 M := by
    have h := Submodule.sub_mem _ (u.glued_sub_planeWave_mem_H10 hΩM hb hinside hu)
      (ambientPlaneSolution_sub_planeWaveH1 hb s K)
    simpa only [sub_sub_sub_cancel_right] using h
  have hUl : Ul - Vl ∈ H10 M := by
    have h := Submodule.sub_mem _ (v.glued_sub_planeWave_mem_H10 hΩM hb hinside hv)
      (ambientPlaneSolution_sub_planeWaveH1 hb s L)
    simpa only [sub_sub_sub_cancel_right] using h
  have h₁ : q (Uk - Vk) Vl = 0 := ambientPlaneSolution_mem_helmholtzSolutions hb hc hs L _ hUk
  have h₂ : q Vk (Ul - Vl) = 0 := by
    have h := congrArg (starRingEnd ℂ) (ambientPlaneSolution_mem_helmholtzSolutions hb hc hs K _ hUl)
    rwa [(helmholtzForm_isSymm M s).eq, map_zero] at h
  have hdiff : q (Uk - Vk) (Ul - Vl) = q Uk Ul - q Vk Vl := by
    simp only [map_sub, LinearMap.sub_apply] at h₁ h₂ ⊢
    linear_combination -h₁ - h₂
  have hsplit := helmholtzForm_decomposition hΩM hΩ.2.2.1 hΩ.2.2.2 s Uk Ul
  dsimp only [Uk, Ul] at hsplit
  rw [u.restrict_glued, v.restrict_glued, u.exterior_restrict_glued, v.exterior_restrict_glued,
    helmholtzForm_of_planeGradients s (exteriorComponentWave_gradient χ outer hb hCb u.coefficient K)
      (exteriorComponentWave_gradient χ outer hb hCb v.coefficient L)] at hsplit
  have hambient := helmholtzForm_ambientPlaneSolution hb hc hs K L
  have hk : ((‖K‖ ^ 2 - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hK)
  have hl : ((‖L‖ ^ 2 - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hL)
  rw [u.correction_eq, v.correction_eq]
  simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul, map_inv₀, Complex.conj_ofReal]
  rw [show helmholtzForm M s (Uk - Vk) (Ul - Vl) = _ from hdiff, show q Uk Ul = _ from hsplit,
    show q Vk Vl = _ from hambient]
  simp only [componentWaveOverlap, hu, hv, star_one, one_mul, Complex.ofReal_mul]
  field_simp
  <;> ring

end PlanarEigenvalueComparison
