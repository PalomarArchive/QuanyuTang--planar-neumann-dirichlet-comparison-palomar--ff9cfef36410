module

public import PlanarEigenvalueComparison.BoundaryMeasure
public import PlanarEigenvalueComparison.BoundaryPairing
public import PlanarEigenvalueComparison.ExteriorComponents
public import PlanarEigenvalueComparison.Restriction
public import PlanarEigenvalueComparison.Laplacian
import Mathlib.Tactic.Ring

/-! # Splitting volume pairings across a Lipschitz interface -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω M : Opens Point}

/-- The part of the ambient open set lying off the closure of the domain. -/
def exteriorWithin (Ω M : Opens Point) : Opens Point := M ⊓ ⟨exterior Ω, isOpen_exterior _⟩

theorem exteriorWithin_le (Ω M : Opens Point) : exteriorWithin Ω M ≤ M := inf_le_left

set_option maxHeartbeats 750000 in
theorem volume_restrict_decomposition (hΩM : Ω ≤ M) (hb : Bornology.IsBounded (Ω : Set Point))
    (hLip : HasLipschitzBoundary (Ω : Set Point)) :
    volume.restrict (M : Set Point) = volume.restrict (Ω : Set Point) + volume.restrict (exteriorWithin Ω M : Set Point) := by
  let V := exteriorWithin Ω M
  have hdis : Disjoint (Ω : Set Point) (V : Set Point) := Set.disjoint_left.mpr
    fun _ hx hV => hV.2 (subset_closure hx)
  have hNull : ∀ᵐ x ∂(volume : Measure Point), x ∉ frontier (Ω : Set Point) := by
    apply ae_iff.mpr
    have he : {x : Point | ¬x ∉ frontier (Ω : Set Point)} = frontier (Ω : Set Point) := by
      ext x
      exact not_not
    rw [he]
    exact volume_frontier_eq_zero Ω.isOpen hb hLip
  have he : (M : Set Point) =ᵐ[volume] (Ω : Set Point) ∪ (V : Set Point) := by
    filter_upwards [hNull] with x hx
    change (x ∈ (M : Set Point)) = (x ∈ (Ω : Set Point) ∪ (V : Set Point))
    apply propext
    constructor
    · intro hxM
      by_cases hxΩ : x ∈ (Ω : Set Point)
      · exact Or.inl hxΩ
      · refine Or.inr ⟨hxM, fun hxcl => hx ?_⟩
        rw [Ω.isOpen.frontier_eq]
        exact ⟨hxcl, hxΩ⟩
    · rintro (h | h)
      · exact hΩM h
      · exact h.1
  exact (Measure.restrict_congr_set he).trans (Measure.restrict_union hdis V.isOpen.measurableSet)

theorem inner_restrictL2_eq_setIntegral {D : Opens Point} (hDM : D ≤ M) (u v : L2 M) :
    ⟪restrictL2 hDM u, restrictL2 hDM v⟫_ℂ = ∫ x in (D : Set Point), ⟪u x, v x⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [restrictL2_ae hDM u, restrictL2_ae hDM v] with x hu hv
  rw [hu, hv]

set_option maxHeartbeats 850000 in
theorem inner_L2_decomposition (hΩM : Ω ≤ M) (hb : Bornology.IsBounded (Ω : Set Point))
    (hLip : HasLipschitzBoundary (Ω : Set Point)) (u v : L2 M) :
    ⟪u, v⟫_ℂ = ⟪restrictL2 hΩM u, restrictL2 hΩM v⟫_ℂ +
      ⟪restrictL2 (exteriorWithin_le Ω M) u, restrictL2 (exteriorWithin_le Ω M) v⟫_ℂ := by
  let f (x : Point) := ⟪u x, v x⟫_ℂ
  let V := exteriorWithin Ω M
  have hI : Integrable f (volume.restrict (M : Set Point)) := MeasureTheory.L2.integrable_inner u v
  have hMeas := volume_restrict_decomposition hΩM hb hLip
  have hI' : Integrable f (volume.restrict (Ω : Set Point) + volume.restrict (V : Set Point)) :=
    (congrArg (fun μ : Measure Point => Integrable f μ) hMeas).mp hI
  rw [inner_restrictL2_eq_setIntegral, inner_restrictL2_eq_setIntegral]
  calc
    _ = ∫ x, f x ∂volume.restrict (M : Set Point) := MeasureTheory.L2.inner_def u v
    _ = ∫ x, f x ∂(volume.restrict (Ω : Set Point) + volume.restrict (V : Set Point)) :=
      congrArg (fun μ : Measure Point => ∫ x, f x ∂μ) hMeas
    _ = _ := integral_add_measure (integrable_add_measure.mp hI').1 (integrable_add_measure.mp hI').2

theorem mass_decomposition (hΩM : Ω ≤ M) (hb : Bornology.IsBounded (Ω : Set Point))
    (hLip : HasLipschitzBoundary (Ω : Set Point)) (u v : H1 M) :
    mass M u v = mass Ω (restrictH1 hΩM u) (restrictH1 hΩM v) +
      mass (exteriorWithin Ω M) (restrictH1 (exteriorWithin_le Ω M) u) (restrictH1 (exteriorWithin_le Ω M) v) := by
  simp only [mass_apply, value_restrictH1]
  exact inner_L2_decomposition hΩM hb hLip _ _

set_option maxHeartbeats 1000000 in
theorem energy_decomposition (hΩM : Ω ≤ M) (hb : Bornology.IsBounded (Ω : Set Point))
    (hLip : HasLipschitzBoundary (Ω : Set Point)) (u v : H1 M) :
    energy M u v = energy Ω (restrictH1 hΩM u) (restrictH1 hΩM v) +
      energy (exteriorWithin Ω M) (restrictH1 (exteriorWithin_le Ω M) u) (restrictH1 (exteriorWithin_le Ω M) v) := by
  simp only [energy_apply, PiLp.inner_apply, gradient_restrictH1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => inner_L2_decomposition hΩM hb hLip _ _

set_option maxHeartbeats 1050000 in
theorem helmholtzForm_decomposition (hΩM : Ω ≤ M) (hb : Bornology.IsBounded (Ω : Set Point))
    (hLip : HasLipschitzBoundary (Ω : Set Point)) (s : ℝ) (u v : H1 M) :
    helmholtzForm M s u v = helmholtzForm Ω s (restrictH1 hΩM u) (restrictH1 hΩM v) +
      helmholtzForm (exteriorWithin Ω M) s (restrictH1 (exteriorWithin_le Ω M) u) (restrictH1 (exteriorWithin_le Ω M) v) := by
  simp only [helmholtzForm, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [energy_decomposition hΩM hb hLip, mass_decomposition hΩM hb hLip]
  ring

set_option maxHeartbeats 1100000 in
theorem boundaryCoordinateForm_decomposition (hΩM : Ω ≤ M) (hb : Bornology.IsBounded (Ω : Set Point))
    (hLip : HasLipschitzBoundary (Ω : Set Point)) (i : Fin 2) (u v : H1 M) :
    boundaryCoordinateForm M i u v = boundaryCoordinateForm Ω i (restrictH1 hΩM u) (restrictH1 hΩM v) +
      boundaryCoordinateForm (exteriorWithin Ω M) i
        (restrictH1 (exteriorWithin_le Ω M) u) (restrictH1 (exteriorWithin_le Ω M) v) := by
  simp only [boundaryCoordinateForm_apply, value_restrictH1, gradient_restrictH1]
  rw [inner_L2_decomposition hΩM hb hLip (H1.gradient M u i) (H1.value M v),
    inner_L2_decomposition hΩM hb hLip (H1.value M u) (H1.gradient M v i)]
  abel

end PlanarEigenvalueComparison
