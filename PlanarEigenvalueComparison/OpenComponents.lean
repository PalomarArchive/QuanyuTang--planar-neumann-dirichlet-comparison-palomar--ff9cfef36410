module

public import PlanarEigenvalueComparison.BoundaryNeighborhoods
import Mathlib.Topology.Connected.LocallyConnected

/-! # Connected components of bounded Lipschitz open sets -/

@[expose] public noncomputable section

open Metric Set TopologicalSpace

namespace PlanarEigenvalueComparison

/-- A nonempty bounded Lipschitz open set, with no connectedness assumption. -/
def IsBoundedLipschitzOpenSet (Ω : Set Point) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ HasLipschitzBoundary Ω

theorem IsAdmissible.isBoundedLipschitzOpenSet {Ω : Set Point} (hΩ : IsAdmissible Ω) :
    IsBoundedLipschitzOpenSet Ω := ⟨hΩ.1, hΩ.2.1.nonempty, hΩ.2.2⟩

/-- The connected components, represented by their subsets of the plane. -/
def openComponents (Ω : Set Point) : Set (Set Point) :=
  {C | ∃ x ∈ Ω, C = connectedComponentIn Ω x}

variable {Ω : Opens Point}

theorem openComponent_subset (C : openComponents (Ω : Set Point)) :
    (C : Set Point) ⊆ (Ω : Set Point) := by
  rcases C with ⟨C, x, hx, rfl⟩
  exact connectedComponentIn_subset _ _

theorem isConnected_openComponent (C : openComponents (Ω : Set Point)) :
    IsConnected (C : Set Point) := by
  rcases C with ⟨C, x, hx, rfl⟩
  exact isConnected_connectedComponentIn_iff.mpr hx

/-- A connected component of an open set is itself open. -/
def componentDomain (C : openComponents (Ω : Set Point)) : Opens Point :=
  ⟨C, by
    rcases C with ⟨C, x, hx, rfl⟩
    exact Ω.isOpen.connectedComponentIn⟩

theorem componentDomain_le (C : openComponents (Ω : Set Point)) : componentDomain C ≤ Ω :=
  openComponent_subset C

theorem exists_mem_openComponent {x : Point} (hx : x ∈ (Ω : Set Point)) :
    ∃ C : openComponents (Ω : Set Point), x ∈ (C : Set Point) :=
  ⟨⟨connectedComponentIn Ω x, x, hx, rfl⟩, mem_connectedComponentIn hx⟩

theorem openComponent_eq_of_mem {C D : openComponents (Ω : Set Point)} {x : Point}
    (hC : x ∈ (C : Set Point)) (hD : x ∈ (D : Set Point)) : C = D := by
  apply Subtype.ext
  rcases C with ⟨C, y, hy, rfl⟩
  rcases D with ⟨D, z, hz, rfl⟩
  exact (connectedComponentIn_eq hC).trans (connectedComponentIn_eq hD).symm

theorem disjoint_openComponents {C D : openComponents (Ω : Set Point)} (hne : C ≠ D) :
    Disjoint (C : Set Point) (D : Set Point) :=
  Set.disjoint_left.mpr fun _ hC hD => hne (openComponent_eq_of_mem hC hD)

theorem iUnion_openComponents (Ω : Opens Point) :
    (⋃ C : openComponents (Ω : Set Point), (C : Set Point)) = (Ω : Set Point) := by
  ext x
  exact mem_iUnion.trans ⟨fun ⟨C, hC⟩ => openComponent_subset C hC, exists_mem_openComponent⟩

theorem closure_openComponent_inter (C : openComponents (Ω : Set Point)) :
    closure (C : Set Point) ∩ (Ω : Set Point) = (C : Set Point) := by
  refine Subset.antisymm ?_ (subset_inter subset_closure (openComponent_subset C))
  rintro p ⟨hpcl, hpΩ⟩
  let D : openComponents (Ω : Set Point) := ⟨connectedComponentIn Ω p, p, hpΩ, rfl⟩
  have hpD : p ∈ (D : Set Point) := mem_connectedComponentIn hpΩ
  obtain ⟨x, hxD, hxC⟩ := _root_.mem_closure_iff.mp hpcl _ (componentDomain D).isOpen hpD
  exact (openComponent_eq_of_mem (C := D) (D := C) (show x ∈ (D : Set Point) from hxD) hxC) ▸ hpD

theorem isOpen_sdiff_openComponent (C : openComponents (Ω : Set Point)) :
    IsOpen ((Ω : Set Point) \ (C : Set Point)) := by
  rw [← closure_openComponent_inter C, sdiff_inter, sdiff_self, union_empty]
  exact Ω.isOpen.sdiff isClosed_closure

theorem frontier_openComponent_subset (C : openComponents (Ω : Set Point)) :
    frontier (C : Set Point) ⊆ frontier (Ω : Set Point) := by
  have hCo : IsOpen (C : Set Point) := (componentDomain C).isOpen
  rw [frontier, frontier, hCo.interior_eq, Ω.isOpen.interior_eq]
  rintro p ⟨hpcl, hpn⟩
  refine ⟨closure_mono (openComponent_subset C) hpcl, fun hpΩ => hpn ?_⟩
  exact (closure_openComponent_inter C).subset ⟨hpcl, hpΩ⟩

private theorem connected_patch_subset_openComponent (C : openComponents (Ω : Set Point))
    {U : Set Point} (ho : IsOpen U) {p : Point} (hp : p ∈ U)
    (hpcl : p ∈ closure (C : Set Point)) (hconn : IsPreconnected (U ∩ (Ω : Set Point))) :
    U ∩ (Ω : Set Point) ⊆ (C : Set Point) := by
  obtain ⟨x, hxU, hxC⟩ := _root_.mem_closure_iff.mp hpcl U ho hp
  have hxc := hconn.subset_connectedComponentIn ⟨hxU, openComponent_subset C hxC⟩ inter_subset_right
  let D : openComponents (Ω : Set Point) :=
    ⟨connectedComponentIn Ω x, x, openComponent_subset C hxC, rfl⟩
  have hxD : x ∈ (D : Set Point) := mem_connectedComponentIn (openComponent_subset C hxC)
  exact openComponent_eq_of_mem hxD hxC ▸ (show U ∩ (Ω : Set Point) ⊆ (D : Set Point) from hxc)

set_option maxHeartbeats 700000 in
/-- Each component of a bounded Lipschitz open set is a bounded Lipschitz domain. -/
theorem isAdmissible_componentDomain (hΩ : IsBoundedLipschitzOpenSet (Ω : Set Point))
    (C : openComponents (Ω : Set Point)) : IsAdmissible (componentDomain C : Set Point) := by
  refine ⟨(componentDomain C).isOpen, isConnected_openComponent C, hΩ.2.2.1.subset (openComponent_subset C), ?_⟩
  intro p hp
  have hpΩ := frontier_openComponent_subset C hp
  obtain ⟨U, hU, hpU, hconn⟩ := hΩ.2.2.2.exists_connected_interior_neighborhood hpΩ
  have hsub := connected_patch_subset_openComponent C hU hpU (frontier_subset_closure hp) hconn.isPreconnected
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU p hpU
  obtain ⟨e, k, r, L, g, hr, hg₀, hLip, hgraph⟩ := hΩ.2.2.2 p hpΩ
  have hsmall : ball (0 : EuclideanSpace ℝ {j : Fin 2 // j ≠ k}) (min r δ) ⊆ ball 0 r :=
    ball_subset_ball (min_le_left _ _)
  refine ⟨e, k, min r δ, L, g, lt_min hr hδ, hg₀, hLip.mono hsmall, fun y hy => ?_⟩
  have hyU := hδU (ball_subset_ball (min_le_right r δ) hy)
  exact (show y ∈ (C : Set Point) ↔ y ∈ (Ω : Set Point) from
    ⟨fun hyC => openComponent_subset C hyC, fun hyΩ => hsub ⟨hyU, hyΩ⟩⟩).trans
      (hgraph y (ball_subset_ball (min_le_left r δ) hy))

set_option maxHeartbeats 650000 in
/-- Compactness of the boundary gives finitely many connected components. -/
theorem finite_openComponents (hΩ : IsBoundedLipschitzOpenSet (Ω : Set Point)) :
    (openComponents (Ω : Set Point)).Finite := by
  classical
  have hcompact : IsCompact (frontier (Ω : Set Point)) :=
    hΩ.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose U hU hmem hconn using fun p : frontier (Ω : Set Point) =>
    hΩ.2.2.2.exists_connected_interior_neighborhood p.property
  obtain ⟨s, hs⟩ := hcompact.elim_finite_subcover U hU fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hmem _⟩
  choose z hz using fun p : frontier (Ω : Set Point) => (hconn p).nonempty
  let D (p : frontier (Ω : Set Point)) := connectedComponentIn Ω (z p)
  refine (s.finite_toSet.image D).subset fun C hC => ?_
  let C' : openComponents (Ω : Set Point) := ⟨C, hC⟩
  have hCne : C ≠ univ := fun he =>
    NormedSpace.unbounded_univ ℝ Point (he ▸ hΩ.2.2.1.subset (openComponent_subset C'))
  obtain ⟨p, hp⟩ := nonempty_frontier_iff.mpr ⟨(isConnected_openComponent C').nonempty, hCne⟩
  obtain ⟨q, hq⟩ := mem_iUnion.mp (hs (frontier_openComponent_subset C' hp))
  obtain ⟨hqs, hpU⟩ := mem_iUnion.mp hq
  have hzC := connected_patch_subset_openComponent C' (hU q) hpU (frontier_subset_closure hp) (hconn q).isPreconnected (hz q)
  let D' : openComponents (Ω : Set Point) := ⟨D q, z q, (hz q).2, rfl⟩
  have hzD : z q ∈ (D' : Set Point) := mem_connectedComponentIn (hz q).2
  exact ⟨q, hqs, congrArg Subtype.val (openComponent_eq_of_mem hzD hzC)⟩

end PlanarEigenvalueComparison
