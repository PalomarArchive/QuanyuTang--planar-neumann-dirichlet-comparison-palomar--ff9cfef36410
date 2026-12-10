module

public import PlanarEigenvalueComparison.ClopenTests
public import PlanarEigenvalueComparison.Laplacian

/-! # Sobolev spaces on relatively clopen open subsets -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω M : Opens Point} (hΩ : Ω ≤ M)

theorem inner_restrictL2_extendL2 (u : L2 M) (v : L2 Ω) :
    ⟪u, extendL2 hΩ v⟫_ℂ = ⟪restrictL2 hΩ u, v⟫_ℂ := by
  calc
    _ = star ⟪extendL2 hΩ v, u⟫_ℂ := (inner_conj_symm _ _).symm
    _ = star ⟪v, restrictL2 hΩ u⟫_ℂ := congrArg star (inner_extendL2_restrictL2 hΩ v u)
    _ = _ := inner_conj_symm _ _

theorem restrictL2_extendL2_eq_zero_of_disjoint {D : Opens Point} (hD : D ≤ M)
    (hd : Disjoint (Ω : Set Point) (D : Set Point)) (u : L2 Ω) :
    restrictL2 hD (extendL2 hΩ u) = 0 := by
  apply Lp.ext
  filter_upwards [restrictL2_ae hD (extendL2 hΩ u),
    ae_restrict_of_ae_restrict_of_subset hD (extendL2_ae hΩ u),
    ae_restrict_mem D.isOpen.measurableSet, Lp.coeFn_zero ℂ 2 (volume.restrict (D : Set Point))] with x hx hy hD' hz
  rw [hx, hy, indicator_of_notMem (fun h => Set.disjoint_left.mp hd h hD'), hz]
  rfl

variable (hclopen : IsOpen ((M : Set Point) \ (Ω : Set Point)))

set_option maxHeartbeats 1200000 in
/-- A Sobolev function on a relatively clopen open subset extends by zero
with no distributional derivative across the relative boundary. -/
def extendClopenH1 (hΩ : Ω ≤ M) (hclopen : IsOpen ((M : Set Point) \ (Ω : Set Point))) : H1 Ω →L[ℂ] H1 M :=
  ((extendAmbient hΩ).comp (H1 Ω).subtypeL).codRestrict (H1 M) fun u => by
    change IsWeakGradient (extendAmbient hΩ u.val).fst (extendAmbient hΩ u.val).snd
    intro i φ
    rw [extendAmbient_fst, extendAmbient_snd_apply, inner_restrictL2_extendL2, inner_restrictL2_extendL2,
      restrictL2_realTestValue_testPartial hΩ hclopen, restrictL2_realTestValue hΩ hclopen]
    exact u.property i (restrictClopenTest hclopen φ)

theorem value_extendClopenH1 (u : H1 Ω) :
    H1.value M (extendClopenH1 hΩ hclopen u) = extendL2 hΩ (H1.value Ω u) :=
  extendAmbient_fst hΩ u.val

theorem gradient_extendClopenH1 (u : H1 Ω) (i : Fin 2) :
    H1.gradient M (extendClopenH1 hΩ hclopen u) i = extendL2 hΩ (H1.gradient Ω u i) :=
  extendAmbient_snd_apply hΩ u.val i

theorem restrictH1_extendClopenH1 (u : H1 Ω) : restrictH1 hΩ (extendClopenH1 hΩ hclopen u) = u := by
  apply H1.value_injective Ω
  rw [value_restrictH1, value_extendClopenH1, restrictL2_extendL2]

theorem restrictH1_extendClopenH1_eq_zero_of_disjoint {D : Opens Point} (hD : D ≤ M)
    (hd : Disjoint (Ω : Set Point) (D : Set Point)) (u : H1 Ω) :
    restrictH1 hD (extendClopenH1 hΩ hclopen u) = 0 := by
  apply H1.value_injective D
  rw [value_restrictH1, value_extendClopenH1, restrictL2_extendL2_eq_zero_of_disjoint hΩ hD hd, map_zero]

theorem extendClopenH1_mem_H10 {u : H1 Ω} (hu : u ∈ H10 Ω) : extendClopenH1 hΩ hclopen u ∈ H10 M := by
  have heq : extendClopenH1 hΩ hclopen u = (extendH10 hΩ ⟨u, hu⟩ : H1 M) := by
    apply H1.value_injective M
    rw [value_extendClopenH1]
    exact (value_extendH10 hΩ ⟨u, hu⟩).symm
  rw [heq]
  exact (extendH10 hΩ ⟨u, hu⟩).property

private theorem map_mem_of_mem_closed_span {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (R : X →L[ℂ] Y) (W : Submodule ℂ Y)
    (hW : IsClosed (W : Set Y)) {T : Set X} (hT : ∀ x ∈ T, R x ∈ W)
    {u : X} (hu : u ∈ (Submodule.span ℂ T).topologicalClosure) : R u ∈ W :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hT : Submodule.span ℂ T ≤ W.comap R.toLinearMap)
    (hW.preimage R.continuous) hu

include hclopen in
theorem restrictH1_mem_H10_of_clopen {u : H1 M} (hu : u ∈ H10 M) : restrictH1 hΩ u ∈ H10 Ω := by
  refine map_mem_of_mem_closed_span (restrictH1 hΩ) (H10 Ω) (Submodule.isClosed_topologicalClosure _)
    (T := range (H1.ofTest (Ω := M))) ?_ hu
  rintro _ ⟨φ, rfl⟩
  rw [restrictH1_ofTest_clopen hΩ hclopen]
  exact H1.ofTest_mem_H10 _

set_option maxHeartbeats 820000 in
theorem helmholtzForm_extendClopenH1_left (s : ℝ) (u : H1 Ω) (v : H1 M) :
    helmholtzForm M s (extendClopenH1 hΩ hclopen u) v = helmholtzForm Ω s u (restrictH1 hΩ v) := by
  have hE : energy M (extendClopenH1 hΩ hclopen u) v = energy Ω u (restrictH1 hΩ v) := by
    simp only [energy_apply, PiLp.inner_apply, gradient_extendClopenH1, gradient_restrictH1, inner_extendL2_restrictL2]
  have hM : mass M (extendClopenH1 hΩ hclopen u) v = mass Ω u (restrictH1 hΩ v) := by
    rw [mass_apply, mass_apply, value_extendClopenH1, value_restrictH1, inner_extendL2_restrictL2]
  change energy M (extendClopenH1 hΩ hclopen u) v - (s : ℂ) * mass M (extendClopenH1 hΩ hclopen u) v =
    energy Ω u (restrictH1 hΩ v) - (s : ℂ) * mass Ω u (restrictH1 hΩ v)
  rw [hE, hM]

theorem helmholtzForm_extendClopenH1_right (s : ℝ) (u : H1 M) (v : H1 Ω) :
    helmholtzForm M s u (extendClopenH1 hΩ hclopen v) = helmholtzForm Ω s (restrictH1 hΩ u) v := by
  calc
    _ = star (helmholtzForm M s (extendClopenH1 hΩ hclopen v) u) :=
      ((helmholtzForm_isSymm M s).eq _ _).symm
    _ = star (helmholtzForm Ω s v (restrictH1 hΩ u)) :=
      congrArg star (helmholtzForm_extendClopenH1_left hΩ hclopen s v u)
    _ = _ := (helmholtzForm_isSymm Ω s).eq _ _

end PlanarEigenvalueComparison
