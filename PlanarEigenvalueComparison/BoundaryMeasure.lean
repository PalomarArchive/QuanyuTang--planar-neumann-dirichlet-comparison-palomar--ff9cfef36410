module

public import PlanarEigenvalueComparison.LipschitzCharts
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod

/-! # Planar Lipschitz boundaries have zero area -/

@[expose] public noncomputable section

open MeasureTheory Metric Set

namespace PlanarEigenvalueComparison

private def chartCoordinates (k : Fin 2) : Point ≃ᵐ ℝ × (Fin 1 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) k)

private theorem chartCoordinates_measurePreserving (k : Fin 2) : MeasurePreserving (chartCoordinates k) :=
  (PiLp.volume_preserving_ofLp (Fin 2)).trans (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) k)

theorem volume_plane_univ : volume (univ : Set Point) = ⊤ := by
  have h := congrArg (fun μ : Measure (ℝ × (Fin 1 → ℝ)) => μ univ) (chartCoordinates_measurePreserving 0).map_eq
  rw [Measure.map_apply (chartCoordinates 0).measurable MeasurableSet.univ, preimage_univ] at h
  rw [h]
  change ((volume : Measure ℝ).prod (volume : Measure (Fin 1 → ℝ))) univ = ⊤
  rw [← univ_prod_univ, Measure.prod_prod, Real.volume_univ]
  exact ENNReal.top_mul (isOpen_univ.measure_ne_zero volume univ_nonempty)

private theorem chartCoordinates_symm_apply_axis (k : Fin 2) (a : ℝ) (z : Fin 1 → ℝ) :
    (chartCoordinates k).symm (a, z) k = a := by
  have h := congrArg Prod.fst ((chartCoordinates k).apply_symm_apply (a, z))
  change (chartCoordinates k).symm (a, z) k = a at h
  exact h

private theorem chartCoordinates_symm_tangent (k : Fin 2) (a : ℝ) (z : Fin 1 → ℝ) :
    tangent k ((chartCoordinates k).symm (a, z)) = tangent k ((chartCoordinates k).symm (0, z)) := by
  ext j
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq j.property
  have ha := congrArg (fun p : ℝ × (Fin 1 → ℝ) => p.2 i) ((chartCoordinates k).apply_symm_apply (a, z))
  have h₀ := congrArg (fun p : ℝ × (Fin 1 → ℝ) => p.2 i) ((chartCoordinates k).apply_symm_apply (0, z))
  change (chartCoordinates k).symm (a, z) (k.succAbove i) = z i at ha
  change (chartCoordinates k).symm (0, z) (k.succAbove i) = z i at h₀
  change (chartCoordinates k).symm (a, z) j.val = (chartCoordinates k).symm (0, z) j.val
  rw [← hi, ha, h₀]

private theorem volume_graph_eq_zero (k : Fin 2) {g : EuclideanSpace ℝ {j : Fin 2 // j ≠ k} → ℝ}
    (hg : Continuous g) : volume {x : Point | x k = g (tangent k x)} = 0 := by
  let E := chartCoordinates k
  let S := {x : Point | x k = g (tangent k x)}
  have hS : MeasurableSet S := (isClosed_eq (PiLp.continuous_apply 2 _ k)
    (hg.comp (continuous_tangent k))).measurableSet
  let T := E.symm ⁻¹' S
  have hT : MeasurableSet T := E.symm.measurable hS
  have hmp : MeasurePreserving E.symm := (chartCoordinates_measurePreserving k).symm E
  have hm : volume T = volume S := by
    rw [← hmp.map_eq, Measure.map_apply E.symm.measurable hS]
  change volume S = 0
  rw [← hm]
  change (volume.prod volume) T = 0
  rw [Measure.prod_apply_symm hT]
  have hsections (z : Fin 1 → ℝ) : (fun a : ℝ => (a, z)) ⁻¹' T =
      {g (tangent k (E.symm (0, z)))} := by
    ext a
    change (E.symm (a, z) k = g (tangent k (E.symm (a, z)))) ↔ a = g (tangent k (E.symm (0, z)))
    rw [chartCoordinates_symm_apply_axis, chartCoordinates_symm_tangent]
  simp_rw [hsections, measure_singleton, lintegral_zero]

set_option maxHeartbeats 680000 in
/-- Every bounded planar Lipschitz open set has a frontier of Lebesgue measure zero. -/
theorem volume_frontier_eq_zero {Ω : Set Point} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hLip : HasLipschitzBoundary Ω) : volume (frontier Ω) = 0 := by
  classical
  have hcompact := hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hpatch (p : frontier Ω) :
      ∃ r : ℝ, 0 < r ∧ volume (frontier Ω ∩ ball p.val r) = 0 := by
    obtain ⟨e, k, r, K, g, hr, _, hg, hchart⟩ := hLip.exists_chart_with_global_profile p.property
    refine ⟨r, hr, ?_⟩
    let m (x : Point) := e (x - p.val)
    let G := {x : Point | x k = g (tangent k x)}
    have hG : MeasurableSet G := (isClosed_eq (PiLp.continuous_apply 2 _ k)
      (hg.continuous.comp (continuous_tangent k))).measurableSet
    have hmp : MeasurePreserving m := by
      have he : MeasurePreserving (e : Point → Point) := e.measurePreserving
      have ht : MeasurePreserving (fun x : Point => x + -p.val) := measurePreserving_add_right volume _
      simpa only [m, Function.comp_def, ← sub_eq_add_neg] using he.comp ht
    have hzero : volume (m ⁻¹' G) = 0 := by
      rw [← Measure.map_apply hmp.measurable hG, hmp.map_eq]
      exact volume_graph_eq_zero k hg.continuous
    apply measure_mono_null _ hzero
    rintro x ⟨hx, hxball⟩
    have hge := (mem_closure_iff_chartHeight_nonneg hg.continuous hchart hxball).mp (frontier_subset_closure hx)
    have hnot : x ∉ Ω := fun h => (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho)) hx h
    have hle := not_lt.mp (fun h => hnot ((hchart x hxball).mpr h))
    exact sub_eq_zero.mp (le_antisymm hle hge)
  choose r hr hzero using hpatch
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover (fun p : frontier Ω => ball p.val (r p))
    (fun _ => isOpen_ball) fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  have hsub : frontier Ω ⊆ ⋃ p ∈ t, frontier Ω ∩ ball p.val (r p) := by
    intro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hpt, hxb⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hpt, hx, hxb⟩⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff t.finite_toSet.countable).mpr fun p _ => hzero p)

end PlanarEigenvalueComparison
