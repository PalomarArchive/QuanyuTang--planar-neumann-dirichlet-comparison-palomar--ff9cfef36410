module

public import PlanarEigenvalueComparison.FilledDomain
public import PlanarEigenvalueComparison.Sobolev
import PlanarEigenvalueComparison.Regularity.Base

/-! # Smooth cutoff functions for the boundary components -/

@[expose] public noncomputable section

open Filter Metric Set TopologicalSpace
open scoped Distributions Topology

namespace PlanarEigenvalueComparison

theorem exists_exteriorComponent_of_mem_frontier {Ω : Set Point} (hΩ : IsAdmissible Ω)
    {p : Point} (hp : p ∈ frontier Ω) : ∃ C ∈ exteriorComponents Ω, p ∈ frontier C := by
  have hpΩ : p ∉ Ω := by
    have h : p ∈ closure Ω \ Ω := hΩ.1.frontier_eq ▸ hp
    exact h.2
  obtain ⟨C, hC, hcl⟩ := belongs_to_closure_exteriorComponent hΩ.1 hΩ.2.1.nonempty hΩ.2.2.1 hΩ.2.2.2 hpΩ
  refine ⟨C, hC, ?_⟩
  obtain ⟨z, _, rfl⟩ := hC
  have ho : IsOpen (connectedComponentIn (exterior Ω) z) := (isOpen_exterior Ω).connectedComponentIn
  rw [ho.frontier_eq]
  exact ⟨hcl, fun hc => connectedComponentIn_subset _ _ hc (frontier_subset_closure hp)⟩

set_option maxHeartbeats 850000 in
/-- A cutoff supported away from all the other exterior components can
equal one on a neighborhood of a compact part of the chosen component's closure. -/
theorem exists_exteriorComponent_cutoff {Ω C K : Set Point} (hΩ : IsAdmissible Ω)
    (hC : C ∈ exteriorComponents Ω) (hK : IsCompact K) (hsub : K ⊆ closure C) :
    ∃ χ : Point → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ p ∈ K, χ =ᶠ[𝓝 p] fun _ => (1 : ℝ)) ∧
      ∀ D ∈ exteriorComponents Ω, D ≠ C → Disjoint (tsupport χ) (closure D) := by
  classical
  let I := {D : exteriorComponents Ω // (D.val : Set Point) ≠ C}
  let _ : Fintype (exteriorComponents Ω) :=
    (finite_exteriorComponents hΩ.1 hΩ.2.1.nonempty hΩ.2.2.1 hΩ.2.2.2).fintype
  let S := ⋃ D : I, closure (D.val.val : Set Point)
  have hS : IsClosed S := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hgood : K ⊆ Sᶜ := by
    intro p hp hbad
    obtain ⟨D, hD⟩ := mem_iUnion.mp hbad
    exact Set.disjoint_left.mp (disjoint_closures_of_exteriorComponents hΩ.1 hΩ.2.2.2 hC D.val.property D.property.symm)
      (hsub hp) hD
  obtain ⟨χ, hχ, hχc, hχS, U, hU, hCU, h1⟩ := FourthRatio.exists_cutoff hK hS.isOpen_compl hgood
  have hdis (D : Set Point) (hD : D ∈ exteriorComponents Ω) (hne : D ≠ C) :
      Disjoint (tsupport χ) (closure D) := Set.disjoint_left.mpr fun _ hp hd => hχS hp
        (mem_iUnion.mpr ⟨⟨⟨D, hD⟩, hne⟩, hd⟩)
  exact ⟨χ, hχ, hχc, fun p hp => Filter.mem_of_superset (hU.mem_nhds (hCU hp)) h1, hdis⟩

/-- A cutoff for an exterior component equals one near that component's
interface and zero near every other interface. -/
theorem exists_boundaryComponent_cutoff {Ω C : Set Point} (hΩ : IsAdmissible Ω)
    (hC : C ∈ exteriorComponents Ω) :
    ∃ χ : Point → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ p ∈ frontier C, χ =ᶠ[𝓝 p] fun _ => (1 : ℝ)) ∧
      (∀ D ∈ exteriorComponents Ω, D ≠ C → Disjoint (tsupport χ) (closure D)) ∧
      ∀ p ∈ frontier Ω, p ∉ frontier C → χ =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
  have hsub : frontier C ⊆ frontier Ω := frontier_exteriorComponent_subset hΩ.1 hC
  have hc : IsCompact (frontier C) :=
    hΩ.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier (hsub.trans frontier_subset_closure)
  obtain ⟨χ, hχ, hχc, hχ₁, hdis⟩ := exists_exteriorComponent_cutoff hΩ hC hc frontier_subset_closure
  refine ⟨χ, hχ, hχc, hχ₁, hdis, ?_⟩
  intro p hp hpC
  obtain ⟨D, hD, hDp⟩ := exists_exteriorComponent_of_mem_frontier hΩ hp
  have hneq : D ≠ C := fun h => hpC (h ▸ hDp)
  have hpχ : p ∉ tsupport χ := fun h => Set.disjoint_left.mp (hdis D hD hneq) h (frontier_subset_closure hDp)
  exact notMem_tsupport_iff_eventuallyEq.mp hpχ

theorem indicator_eventuallyEq_zero_outside {Ω : Set Point} (ho : IsOpen Ω)
    {f : Point → ℂ} (hzero : ∀ p ∈ frontier Ω, f =ᶠ[𝓝 p] 0) {x : Point} (hx : x ∉ Ω) :
    Ω.indicator f =ᶠ[𝓝 x] 0 := by
  by_cases hcl : x ∈ closure Ω
  · have hfront : x ∈ frontier Ω := by rw [ho.frontier_eq]; exact ⟨hcl, hx⟩
    filter_upwards [hzero x hfront] with p hp
    by_cases h : p ∈ Ω <;> simp [h, hp]
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with p hp
    exact indicator_of_notMem (fun h => hp (subset_closure h)) _

/-- A smooth function that vanishes near the boundary can be cut off at the
boundary to produce a compactly supported smooth test function. -/
def testOfVanishingNearBoundary {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    {f : Point → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hzero : ∀ p ∈ frontier (Ω : Set Point), f =ᶠ[𝓝 p] 0) : 𝓓(Ω, ℂ) := by
  let U := (Ω : Set Point)
  have hts : tsupport (U.indicator f) ⊆ U := by
    intro x hx
    by_contra h
    have he := indicator_eventuallyEq_zero_outside Ω.isOpen hzero h
    have hf' := mem_closure_iff_frequently.mp hx
    exact hf' (he.mono fun _ hy hz => hz hy)
  have hcont : ContDiff ℝ (⊤ : ℕ∞) (U.indicator f) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · have he : U.indicator f =ᶠ[𝓝 x] f :=
        Filter.mem_of_superset (Ω.isOpen.mem_nhds hx) fun _ hy => indicator_of_mem hy _
      exact hf.contDiffAt.congr_of_eventuallyEq he
    · exact contDiffAt_const.congr_of_eventuallyEq (indicator_eventuallyEq_zero_outside Ω.isOpen hzero hx)
  exact ⟨U.indicator f, hcont,
    hb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) (hts.trans subset_closure), hts⟩

theorem testOfVanishingNearBoundary_apply {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    {f : Point → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hzero : ∀ p ∈ frontier (Ω : Set Point), f =ᶠ[𝓝 p] 0)
    {x : Point} (hx : x ∈ (Ω : Set Point)) : testOfVanishingNearBoundary hb hf hzero x = f x :=
  indicator_of_mem hx f

end PlanarEigenvalueComparison
