module

public import PlanarEigenvalueComparison.BoundaryNeighborhoods
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic.NormNum

/-! # Finite exterior components of a bounded Lipschitz domain -/

@[expose] public noncomputable section

open Metric Set

namespace PlanarEigenvalueComparison

/-- The open exterior of a set, including every open hole. -/
def exterior (Ω : Set Point) : Set Point := (closure Ω)ᶜ

theorem isOpen_exterior (Ω : Set Point) : IsOpen (exterior Ω) := isClosed_closure.isOpen_compl

/-- The connected components of the open exterior, represented as subsets of the plane. -/
def exteriorComponents (Ω : Set Point) : Set (Set Point) :=
  {C | ∃ z ∈ exterior Ω, C = connectedComponentIn (exterior Ω) z}

private theorem eq_of_mem_exterior_components {Ω C D : Set Point} {z : Point}
    (hC : C ∈ exteriorComponents Ω) (hD : D ∈ exteriorComponents Ω) (hzC : z ∈ C) (hzD : z ∈ D) :
    C = D := by
  obtain ⟨x, _, rfl⟩ := hC
  obtain ⟨y, _, rfl⟩ := hD
  exact (connectedComponentIn_eq hzC).trans (connectedComponentIn_eq hzD).symm

theorem frontier_exteriorComponent_subset {Ω C : Set Point} (ho : IsOpen Ω)
    (hC : C ∈ exteriorComponents Ω) : frontier C ⊆ frontier Ω := by
  obtain ⟨z, hz, rfl⟩ := hC
  let C := connectedComponentIn (exterior Ω) z
  have hCo : IsOpen C := (isOpen_exterior Ω).connectedComponentIn
  have hCsub : C ⊆ exterior Ω := connectedComponentIn_subset _ _
  intro p hp
  have hpc : p ∈ closure C ∧ p ∉ C := by
    change p ∈ frontier C at hp
    simpa only [frontier, hCo.interior_eq, mem_sdiff] using hp
  have hpΩ : p ∈ closure Ω := by
    by_contra he
    have he' : p ∈ exterior Ω := he
    let D := connectedComponentIn (exterior Ω) p
    have hDo : IsOpen D := (isOpen_exterior Ω).connectedComponentIn
    have hpD : p ∈ D := mem_connectedComponentIn he'
    obtain ⟨y, hyD, hyC⟩ := _root_.mem_closure_iff.mp hpc.1 D hDo hpD
    have hEq : C = D := eq_of_mem_exterior_components ⟨z, hz, rfl⟩ ⟨p, he', rfl⟩ hyC hyD
    exact hpc.2 (hEq.symm ▸ hpD)
  have hpnot : p ∉ Ω := by
    intro h
    obtain ⟨y, hyΩ, hyC⟩ := _root_.mem_closure_iff.mp hpc.1 Ω ho h
    exact hCsub hyC (subset_closure hyΩ)
  simpa only [frontier, ho.interior_eq, mem_sdiff] using And.intro hpΩ hpnot

/-- Each exterior component of a nonempty set has a boundary point. -/
theorem frontier_exteriorComponent_nonempty {Ω C : Set Point} (hne : Ω.Nonempty)
    (hC : C ∈ exteriorComponents Ω) : (frontier C).Nonempty := by
  obtain ⟨z, hz, rfl⟩ := hC
  apply nonempty_frontier_iff.mpr
  refine ⟨⟨z, mem_connectedComponentIn hz⟩, ?_⟩
  obtain ⟨p, hp⟩ := hne
  intro h
  have hPC : p ∈ connectedComponentIn (exterior Ω) z := h.symm ▸ mem_univ p
  exact connectedComponentIn_subset _ _ hPC (subset_closure hp)

set_option maxHeartbeats 650000 in
/-- A bounded nonempty Lipschitz open set has only finitely many exterior
components. Each component meets one of finitely many connected exterior
patches covering the boundary. -/
theorem finite_exteriorComponents {Ω : Set Point} (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hb : Bornology.IsBounded Ω) (hLip : HasLipschitzBoundary Ω) : (exteriorComponents Ω).Finite := by
  classical
  have hcompact : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose U hU hmem hconn using fun p : frontier Ω => hLip.exists_connected_exterior_neighborhood p.property
  obtain ⟨s, hs⟩ := hcompact.elim_finite_subcover U hU fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hmem _⟩
  choose z hz using fun p : frontier Ω => (hconn p).nonempty
  let D (p : frontier Ω) := connectedComponentIn (exterior Ω) (z p)
  have hD (p : frontier Ω) : D p ∈ exteriorComponents Ω := ⟨z p, (hz p).2, rfl⟩
  have hsub (p : frontier Ω) : U p ∩ exterior Ω ⊆ D p :=
    (hconn p).isPreconnected.subset_connectedComponentIn (hz p) inter_subset_right
  refine (s.finite_toSet.image D).subset fun C hC => ?_
  obtain ⟨p, hp⟩ := frontier_exteriorComponent_nonempty hne hC
  have hpΩ := frontier_exteriorComponent_subset ho hC hp
  obtain ⟨q, hq⟩ := mem_iUnion.mp (hs hpΩ)
  obtain ⟨hqs, hpU⟩ := mem_iUnion.mp hq
  have hpcl : p ∈ closure C := frontier_subset_closure hp
  obtain ⟨y, hyU, hyC⟩ := _root_.mem_closure_iff.mp hpcl (U q) (hU q) hpU
  have hyE : y ∈ exterior Ω := by
    obtain ⟨x, _, rfl⟩ := hC
    exact connectedComponentIn_subset _ _ hyC
  have heq : C = D q := eq_of_mem_exterior_components hC (hD q) hyC (hsub q ⟨hyU, hyE⟩)
  exact ⟨q, hqs, heq.symm⟩

/-- The complement of a closed disk of positive radius is connected. -/
theorem isConnected_outside_closedBall {R : ℝ} (hR : 0 < R) :
    IsConnected (closedBall (0 : Point) R)ᶜ := by
  have hDimension : 1 < Module.rank ℝ Point := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let f : ℝ × Point → Point := fun z => z.1 • z.2
  have hImage : f '' (Ioi R ×ˢ sphere (0 : Point) 1) = (closedBall (0 : Point) R)ᶜ := by
    ext x
    constructor
    · rintro ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩
      have hr' : R < r := hr
      have hy' : ‖y‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hy
      change ¬ f (r, y) ∈ closedBall (0 : Point) R
      rw [mem_closedBall, dist_zero_right, not_le]
      change R < ‖r • y‖
      rw [norm_smul, Real.norm_of_nonneg (hR.trans hr').le, hy', mul_one]
      exact hr'
    · intro hx
      have hlt : R < ‖x‖ := by simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hx
      have hxnorm : 0 < ‖x‖ := hR.trans hlt
      let u := ‖x‖⁻¹ • x
      have hu : u ∈ sphere (0 : Point) 1 := by
        rw [mem_sphere, dist_zero_right]
        change ‖‖x‖⁻¹ • x‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxnorm.le), inv_mul_cancel₀ hxnorm.ne']
      refine ⟨(‖x‖, u), ⟨hlt, hu⟩, ?_⟩
      change ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hxnorm.ne', one_smul]
  rw [← hImage]
  exact (isConnected_Ioi.prod (isConnected_sphere hDimension 0 zero_le_one)).image f
    (continuous_fst.smul continuous_snd).continuousOn

/-- For a bounded planar set, the exterior has a unique unbounded component. -/
theorem existsUnique_unbounded_exteriorComponent {Ω : Set Point} (hb : Bornology.IsBounded Ω) :
    ∃! C : Set Point, C ∈ exteriorComponents Ω ∧ ¬ Bornology.IsBounded C := by
  obtain ⟨R, hR, hball⟩ := hb.isCompact_closure.isBounded.subset_closedBall_lt 0 (0 : Point)
  let B := (closedBall (0 : Point) R)ᶜ
  have hBsub : B ⊆ exterior Ω := compl_subset_compl.mpr hball
  have hBconn : IsConnected B := isConnected_outside_closedBall hR
  obtain ⟨x, hx⟩ := hBconn.nonempty
  let C := connectedComponentIn (exterior Ω) x
  have hC : C ∈ exteriorComponents Ω := ⟨x, hBsub hx, rfl⟩
  have hBC : B ⊆ C := hBconn.isPreconnected.subset_connectedComponentIn hx hBsub
  have hBnot : ¬ Bornology.IsBounded B := by
    intro h
    have hu := (isBounded_closedBall (x := (0 : Point)) (r := R)).union h
    change Bornology.IsBounded (closedBall (0 : Point) R ∪ (closedBall (0 : Point) R)ᶜ) at hu
    rw [union_compl_self] at hu
    exact NormedSpace.unbounded_univ ℝ Point hu
  refine ⟨C, ⟨hC, fun hc => hBnot (hc.subset hBC)⟩, fun D hD => ?_⟩
  have hDx : ¬ D ⊆ closedBall (0 : Point) R := fun h => hD.2 (isBounded_closedBall.subset h)
  obtain ⟨y, hyD, hyB⟩ := not_subset.mp hDx
  exact eq_of_mem_exterior_components hD.1 hC hyD (hBC hyB)

/-- Distinct exterior components of a Lipschitz open set have disjoint closures. -/
theorem disjoint_closures_of_exteriorComponents {Ω C D : Set Point} (ho : IsOpen Ω)
    (hLip : HasLipschitzBoundary Ω) (hC : C ∈ exteriorComponents Ω) (hD : D ∈ exteriorComponents Ω)
    (hne : C ≠ D) : Disjoint (closure C) (closure D) := by
  rw [Set.disjoint_left]
  intro p hpC hpD
  obtain ⟨x, _, hCeq⟩ := (show C ∈ exteriorComponents Ω from hC)
  obtain ⟨y, _, hDeq⟩ := (show D ∈ exteriorComponents Ω from hD)
  have hCo : IsOpen C := hCeq.symm ▸ (isOpen_exterior Ω).connectedComponentIn
  by_cases hpc : p ∈ C
  · obtain ⟨z, hzC, hzD⟩ := _root_.mem_closure_iff.mp hpD C hCo hpc
    exact hne (eq_of_mem_exterior_components hC hD hzC hzD)
  have hfront : p ∈ frontier C := by simpa only [frontier, hCo.interior_eq, mem_sdiff] using And.intro hpC hpc
  obtain ⟨U, hU, hpU, hconn⟩ := hLip.exists_connected_exterior_neighborhood
    (frontier_exteriorComponent_subset ho hC hfront)
  obtain ⟨u, huU, huC⟩ := _root_.mem_closure_iff.mp hpC U hU hpU
  obtain ⟨v, hvU, hvD⟩ := _root_.mem_closure_iff.mp hpD U hU hpU
  have huE : u ∈ exterior Ω := connectedComponentIn_subset _ _ (hCeq ▸ huC)
  have hvE : v ∈ exterior Ω := connectedComponentIn_subset _ _ (hDeq ▸ hvD)
  have hpart : U ∩ exterior Ω ⊆ connectedComponentIn (exterior Ω) u :=
    hconn.isPreconnected.subset_connectedComponentIn ⟨huU, huE⟩ inter_subset_right
  have huEq : C = connectedComponentIn (exterior Ω) u := hCeq.trans (connectedComponentIn_eq (hCeq ▸ huC))
  exact hne (eq_of_mem_exterior_components hC hD (huEq.symm ▸ hpart ⟨hvU, hvE⟩) hvD)

end PlanarEigenvalueComparison
