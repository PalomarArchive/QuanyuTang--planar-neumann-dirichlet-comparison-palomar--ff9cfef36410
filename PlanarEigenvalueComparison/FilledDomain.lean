module

public import PlanarEigenvalueComparison.ExteriorComponents
import Mathlib.Tactic.Linarith

/-! # Filling the bounded complementary components of a Lipschitz domain -/

@[expose] public noncomputable section

open Metric Set

namespace PlanarEigenvalueComparison

private theorem chartHeight_neg_coordinates {p : Point} (e : Point ≃ₗᵢ[ℝ] Point) (k : Fin 2)
    (g : EuclideanSpace ℝ {j : Fin 2 // j ≠ k} → ℝ) (x : Point) :
    chartHeight p (e.trans (LinearIsometryEquiv.neg ℝ : Point ≃ₗᵢ[ℝ] Point)) k (fun z => -g (-z)) x =
      -chartHeight p e k g x := by
  have ht (y : Point) : tangent k (-y) = -tangent k y := by
    ext i
    rfl
  simp only [chartHeight, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_neg, ht, neg_neg,
    PiLp.neg_apply]
  linarith

private theorem exists_exterior_chart {Ω : Set Point} (hLip : HasLipschitzBoundary Ω) {p : Point}
    (hp : p ∈ frontier Ω) :
    ∃ (e : Point ≃ₗᵢ[ℝ] Point) (k : Fin 2) (r : ℝ) (K : NNReal)
      (g : EuclideanSpace ℝ {j : Fin 2 // j ≠ k} → ℝ),
      0 < r ∧ g 0 = 0 ∧ LipschitzWith K g ∧ ∀ x ∈ ball p r, x ∈ exterior Ω ↔ 0 < chartHeight p e k g x := by
  obtain ⟨e, k, r, K, g, hr, h₀, hg, hchart⟩ := hLip.exists_chart_with_global_profile hp
  have hng : LipschitzWith K (fun z => -g (-z)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa only [dist_neg_neg] using hg.dist_le_mul (-x) (-y)
  refine ⟨e.trans (LinearIsometryEquiv.neg ℝ : Point ≃ₗᵢ[ℝ] Point), k, r, K,
    fun z => -g (-z), hr, by simp [h₀], hng, ?_⟩
  intro x hx
  rw [chartHeight_neg_coordinates]
  change (x ∉ closure Ω) ↔ 0 < -chartHeight p e k g x
  rw [mem_closure_iff_chartHeight_nonneg hg.continuous hchart hx, not_le, neg_pos]

theorem HasLipschitzBoundary.exterior {Ω : Set Point} (hLip : HasLipschitzBoundary Ω) :
    HasLipschitzBoundary (exterior Ω) := by
  intro p hp
  have hp' : p ∈ frontier Ω := by
    apply frontier_closure_subset
    change p ∈ frontier ((closure Ω)ᶜ) at hp
    rwa [frontier_compl] at hp
  obtain ⟨e, k, r, K, g, hr, h₀, hg, hchart⟩ := exists_exterior_chart hLip hp'
  exact ⟨e, k, r, K, g, hr, h₀, hg.lipschitzOnWith, fun x hx => (hchart x hx).trans sub_pos⟩

theorem closure_exterior_eq_compl {Ω : Set Point} (ho : IsOpen Ω) (hLip : HasLipschitzBoundary Ω) :
    closure (exterior Ω) = Ωᶜ := by
  apply le_antisymm (closure_minimal (compl_subset_compl.mpr subset_closure) ho.isClosed_compl)
  intro p hp
  by_cases hp' : p ∈ closure Ω
  · have hfront : p ∈ frontier Ω := by rw [ho.frontier_eq]; exact ⟨hp', hp⟩
    obtain ⟨e, k, r, K, g, hr, h₀, hg, hchart⟩ := exists_exterior_chart hLip hfront
    apply (mem_closure_iff_chartHeight_nonneg hg.continuous hchart (mem_ball_self hr)).mpr
    have ht : tangent k (0 : Point) = 0 := by ext i; rfl
    simp [chartHeight, ht, h₀]
  · exact subset_closure hp'

theorem HasLipschitzBoundary.exteriorComponent {Ω C : Set Point} (ho : IsOpen Ω)
    (hLip : HasLipschitzBoundary Ω) (hC : C ∈ exteriorComponents Ω) : HasLipschitzBoundary C := by
  intro p hp
  have hp' := frontier_exteriorComponent_subset ho hC hp
  obtain ⟨U, hopen, hpU, hconn⟩ := hLip.exists_connected_exterior_neighborhood hp'
  obtain ⟨x, hx, hxeq⟩ := hC
  have hpcl : p ∈ closure C := frontier_subset_closure hp
  obtain ⟨z, hzU, hzC⟩ := _root_.mem_closure_iff.mp hpcl U hopen hpU
  have hCsub : C ⊆ PlanarEigenvalueComparison.exterior Ω := hxeq.symm ▸ connectedComponentIn_subset _ _
  have hUsub : U ∩ PlanarEigenvalueComparison.exterior Ω ⊆ C := by
    rw [hxeq, connectedComponentIn_eq (hxeq ▸ hzC)]
    exact hconn.isPreconnected.subset_connectedComponentIn ⟨hzU, hCsub hzC⟩ inter_subset_right
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hopen p hpU
  obtain ⟨e, k, r, K, g, hr, h₀, hg, hchart⟩ := exists_exterior_chart hLip hp'
  refine ⟨e, k, min r r₀, K, g, lt_min hr hr₀, h₀, hg.lipschitzOnWith, fun y hy => ?_⟩
  have hy₁ : y ∈ ball p r := ball_subset_ball (min_le_left _ _) hy
  have hy₂ : y ∈ U := hball (ball_subset_ball (min_le_right _ _) hy)
  constructor
  · intro h
    exact sub_pos.mp ((hchart y hy₁).mp (hCsub h))
  · intro h
    exact hUsub ⟨hy₂, (hchart y hy₁).mpr (sub_pos.mpr h)⟩

theorem exteriorComponent_closure_subset_compl {Ω C : Set Point} (ho : IsOpen Ω)
    (hC : C ∈ exteriorComponents Ω) : closure C ⊆ Ωᶜ := by
  obtain ⟨z, _, rfl⟩ := hC
  exact closure_minimal ((connectedComponentIn_subset _ _).trans (compl_subset_compl.mpr subset_closure))
    ho.isClosed_compl

theorem belongs_to_closure_exteriorComponent {Ω : Set Point} (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hb : Bornology.IsBounded Ω) (hLip : HasLipschitzBoundary Ω) {p : Point} (hp : p ∉ Ω) :
    ∃ C ∈ exteriorComponents Ω, p ∈ closure C := by
  have hE : exterior Ω = ⋃ C ∈ exteriorComponents Ω, C := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩⟩
    · intro hx
      obtain ⟨C, hC⟩ := mem_iUnion.mp hx
      obtain ⟨⟨z, hz, rfl⟩, hxC⟩ := mem_iUnion.mp hC
      exact connectedComponentIn_subset _ _ hxC
  have h : p ∈ closure (exterior Ω) := by rwa [closure_exterior_eq_compl ho hLip]
  rw [hE, (finite_exteriorComponents ho hne hb hLip).closure_biUnion] at h
  obtain ⟨C, hC⟩ := mem_iUnion.mp h
  obtain ⟨hC', hpC⟩ := mem_iUnion.mp hC
  exact ⟨C, hC', hpC⟩

theorem exists_compl_closedBall_subset_unboundedComponent {Ω C : Set Point} (hb : Bornology.IsBounded Ω)
    (hC : C ∈ exteriorComponents Ω) (hCu : ¬ Bornology.IsBounded C) :
    ∃ R > 0, (closedBall (0 : Point) R)ᶜ ⊆ C := by
  obtain ⟨R, hR, hball⟩ := hb.isCompact_closure.isBounded.subset_closedBall_lt 0 (0 : Point)
  let S := (closedBall (0 : Point) R)ᶜ
  have hSsub : S ⊆ exterior Ω := compl_subset_compl.mpr hball
  have hSC : ¬ C ⊆ closedBall (0 : Point) R := fun h => hCu (isBounded_closedBall.subset h)
  obtain ⟨x, hxC, hxS⟩ := not_subset.mp hSC
  obtain ⟨y, _, hCeq⟩ := hC
  have hCeq' := hCeq.trans (connectedComponentIn_eq (hCeq ▸ hxC))
  have hsub : S ⊆ C := hCeq'.symm ▸
    (isConnected_outside_closedBall hR).isPreconnected.subset_connectedComponentIn hxS hSsub
  exact ⟨R, hR, hsub⟩

theorem bounded_exterior_of_unbounded_exteriorComponent {Ω C : Set Point} (hb : Bornology.IsBounded Ω)
    (hC : C ∈ exteriorComponents Ω) (hCu : ¬ Bornology.IsBounded C) :
    Bornology.IsBounded (exterior C) := by
  obtain ⟨R, _, hsub⟩ := exists_compl_closedBall_subset_unboundedComponent hb hC hCu
  apply isBounded_closedBall.subset
  intro x hx
  by_contra h
  exact hx (subset_closure (hsub h))

/-- The open set obtained by adjoining to `Ω` its bounded complementary
components and the interfaces around those components. -/
theorem isAdmissible_filled_domain {Ω C : Set Point} (hΩ : IsAdmissible Ω)
    (hC : C ∈ exteriorComponents Ω) (hCu : ¬ Bornology.IsBounded C) : IsAdmissible (exterior C) := by
  classical
  obtain ⟨ho, hconn, hb, hLip⟩ := hΩ
  refine ⟨isOpen_exterior C, ?_, bounded_exterior_of_unbounded_exteriorComponent hb hC hCu,
    (hLip.exteriorComponent ho hC).exterior⟩
  have hΩC : Ω ⊆ exterior C := by
    intro x hx h
    exact exteriorComponent_closure_subset_compl ho hC h hx
  let U (D : exteriorComponents Ω) := Ω ∪ if (D : Set Point) = C then ∅ else closure (D : Set Point)
  have hU : exterior C = ⋃ D, U D := by
    ext x
    constructor
    · intro hx
      by_cases hxΩ : x ∈ Ω
      · exact mem_iUnion.mpr ⟨⟨C, hC⟩, Or.inl hxΩ⟩
      · obtain ⟨D, hD, hxD⟩ := belongs_to_closure_exteriorComponent ho hconn.nonempty hb hLip hxΩ
        have hDC : D ≠ C := fun h => hx (h ▸ hxD)
        exact mem_iUnion.mpr ⟨⟨D, hD⟩, Or.inr (by simpa [hDC] using hxD)⟩
    · intro hx
      obtain ⟨D, hxD⟩ := mem_iUnion.mp hx
      rcases hxD with hxΩ | hxD
      · exact hΩC hxΩ
      · by_cases hDC : (D : Set Point) = C
        · simp [hDC] at hxD
        · have hd : x ∈ closure (D : Set Point) := by simpa [hDC] using hxD
          intro hxC
          exact Set.disjoint_left.mp (disjoint_closures_of_exteriorComponents ho hLip D.property hC hDC) hd hxC
  have hconnU (D : exteriorComponents Ω) : IsPreconnected (U D) := by
    by_cases hDC : (D : Set Point) = C
    · simpa [U, hDC] using hconn.isPreconnected
    have hconnD : IsConnected (D : Set Point) := by
      obtain ⟨z, hz, he⟩ := D.property
      rw [he]
      exact isConnected_connectedComponentIn_iff.mpr hz
    obtain ⟨p, hp⟩ := frontier_exteriorComponent_nonempty hconn.nonempty D.property
    have hpΩ : p ∈ closure Ω := frontier_subset_closure (frontier_exteriorComponent_subset ho D.property hp)
    have hpD : p ∈ closure (D : Set Point) := frontier_subset_closure hp
    have hsmall : IsPreconnected (Ω ∪ {p}) := hconn.isPreconnected.subset_closure subset_union_left
      (union_subset subset_closure (singleton_subset_iff.mpr hpΩ))
    have hlarge := hsmall.union' ⟨p, Or.inr (mem_singleton _), hpD⟩ hconnD.closure.isPreconnected
    change IsPreconnected (Ω ∪ if (D : Set Point) = C then ∅ else closure (D : Set Point))
    rw [if_neg hDC]
    have he : (Ω ∪ {p}) ∪ closure (D : Set Point) = Ω ∪ closure (D : Set Point) := by
      rw [union_assoc, union_eq_right.mpr (singleton_subset_iff.mpr hpD)]
    exact he ▸ hlarge
  refine ⟨hconn.nonempty.mono hΩC, ?_⟩
  rw [hU]
  exact isPreconnected_iUnion (hconn.nonempty.mono (subset_iInter fun D => subset_union_left)) hconnU

end PlanarEigenvalueComparison
