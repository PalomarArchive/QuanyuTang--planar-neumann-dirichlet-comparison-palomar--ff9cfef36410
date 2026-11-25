module

public import PlanarEigenvalueComparison.BoundaryCutoffs
public import PlanarEigenvalueComparison.SmoothSobolev

/-! # Simultaneous cutoffs of the finitely many exterior components -/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Topology

namespace PlanarEigenvalueComparison

/-- One smooth cutoff for each exterior component. The cutoff is one near
its interface and is supported away from every other exterior component. -/
structure ComponentCutoffs (Ω : Set Point) where
  cutoff : exteriorComponents Ω → Point → ℝ
  smooth : ∀ C, ContDiff ℝ (⊤ : ℕ∞) (cutoff C)
  compact : ∀ C, HasCompactSupport (cutoff C)
  near_frontier : ∀ C : exteriorComponents Ω, ∀ p ∈ frontier (C : Set Point), cutoff C =ᶠ[𝓝 p] 1
  inside_bounded : ∀ C : exteriorComponents Ω, Bornology.IsBounded (C : Set Point) → ∀ p ∈ (C : Set Point), cutoff C p = 1
  disjoint_support : ∀ C D : exteriorComponents Ω, D ≠ C → Disjoint (tsupport (cutoff C)) (closure (D : Set Point))

theorem exists_componentCutoffs {Ω : Set Point} (hΩ : IsAdmissible Ω) : Nonempty (ComponentCutoffs Ω) := by
  classical
  have h (C : exteriorComponents Ω) :
      ∃ f : Point → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
        (∀ p ∈ frontier (C : Set Point), f =ᶠ[𝓝 p] 1) ∧
        (Bornology.IsBounded (C : Set Point) → ∀ p ∈ (C : Set Point), f p = 1) ∧
        ∀ D : exteriorComponents Ω, D ≠ C → Disjoint (tsupport f) (closure (D : Set Point)) := by
    by_cases hb : Bornology.IsBounded (C : Set Point)
    · obtain ⟨f, hf, hc, h₁, hdis⟩ := exists_exteriorComponent_cutoff hΩ C.property hb.isCompact_closure Subset.rfl
      exact ⟨f, hf, hc, fun p hp => h₁ p (frontier_subset_closure hp),
        fun _ p hp => (h₁ p (subset_closure hp)).self_of_nhds,
        fun D hDC => hdis D D.property (fun he => hDC (Subtype.ext he))⟩
    · obtain ⟨f, hf, hc, h₁, hdis, _⟩ := exists_boundaryComponent_cutoff hΩ C.property
      exact ⟨f, hf, hc, h₁, fun h => (hb h).elim,
        fun D hDC => hdis D D.property (fun he => hDC (Subtype.ext he))⟩
  choose f hf hc h₁ hInside hdis using h
  exact ⟨⟨f, hf, hc, h₁, hInside, hdis⟩⟩

variable {Ω : Set Point} (χ : ComponentCutoffs Ω)

theorem ComponentCutoffs.eq_zero_of_mem_other (C D : exteriorComponents Ω) (hDC : D ≠ C)
    {p : Point} (hp : p ∈ closure (D : Set Point)) : χ.cutoff C p = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_left.mp (χ.disjoint_support C D hDC) h hp

theorem ComponentCutoffs.eventually_const_near_frontier (hΩ : IsAdmissible Ω) (C : exteriorComponents Ω)
    {p : Point} (hp : p ∈ frontier Ω) : ∃ c : ℝ, χ.cutoff C =ᶠ[𝓝 p] fun _ => c := by
  obtain ⟨D, hD, hpD⟩ := exists_exteriorComponent_of_mem_frontier hΩ hp
  let d : exteriorComponents Ω := ⟨D, hD⟩
  by_cases he : d = C
  · have hp' : p ∈ frontier (d : Set Point) := hpD
    rw [he] at hp'
    exact ⟨1, χ.near_frontier C p hp'⟩
  · have hn : p ∉ tsupport (χ.cutoff C) := fun h =>
      Set.disjoint_left.mp (χ.disjoint_support C d he) h (frontier_subset_closure hpD)
    exact ⟨0, notMem_tsupport_iff_eventuallyEq.mp hn⟩

/-- The cutoff as a complex Sobolev class on an arbitrary open set. -/
def ComponentCutoffs.sobolev (M : Opens Point) (C : exteriorComponents Ω) : H1 M :=
  compactSmoothH1 M (Complex.ofRealCLM.contDiff.comp (χ.smooth C))
    ((χ.compact C).comp_left Complex.ofReal_zero)

theorem ComponentCutoffs.value_sobolev_ae (M : Opens Point) (C : exteriorComponents Ω) :
    H1.value M (χ.sobolev M C) =ᵐ[MeasureTheory.volume.restrict (M : Set Point)]
      fun x => (χ.cutoff C x : ℂ) := value_compactSmoothH1_ae _ _ _

theorem ComponentCutoffs.restrict_sobolev {M W : Opens Point} (hMW : M ≤ W) (C : exteriorComponents Ω) :
    restrictH1 hMW (χ.sobolev W C) = χ.sobolev M C := restrictH1_compactSmoothH1 hMW _ _

variable {M : Opens Point}

/-- The weak divergence vanishes if the field pairs trivially with gradients
of test functions from the zero-trace Sobolev space. -/
@[expose]
def HasZeroDivergence (W : GradientL2 M) : Prop := ∀ v ∈ H10 M, ⟪H1.gradient M v, W⟫_ℂ = 0

/-- The component flux of a field, measured by testing with a cutoff. -/
@[expose]
def componentFlux (χ : ComponentCutoffs (M : Set Point)) (C : exteriorComponents (M : Set Point))
    (W : GradientL2 M) : ℂ := ⟪H1.gradient M (χ.sobolev M C), W⟫_ℂ

end PlanarEigenvalueComparison
