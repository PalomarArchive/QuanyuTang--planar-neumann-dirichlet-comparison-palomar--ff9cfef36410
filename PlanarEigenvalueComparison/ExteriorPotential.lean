module

public import PlanarEigenvalueComparison.ComponentCutoffs
public import PlanarEigenvalueComparison.DirichletSupport
public import PlanarEigenvalueComparison.Rellich
import PlanarEigenvalueComparison.BoundaryMeasure

/-! # Constants of a global potential on the exterior components -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Metric Set TopologicalSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

private theorem volume_unbounded_exteriorComponent (hb : Bornology.IsBounded (Ω : Set Point))
    {C : Set Point} (hC : C ∈ exteriorComponents Ω) (hu : ¬ Bornology.IsBounded C) : volume C = ⊤ := by
  obtain ⟨R, _, hR⟩ := exists_compl_closedBall_subset_unboundedComponent hb hC hu
  have htop : volume ((closedBall (0 : Point) R)ᶜ) = ⊤ := by
    by_contra h
    have he := measure_add_measure_compl (μ := (volume : Measure Point))
      (measurableSet_closedBall (x := (0 : Point)) (ε := R))
    exact (ENNReal.add_ne_top.mpr ⟨measure_closedBall_lt_top.ne, h⟩) (he.trans volume_plane_univ)
  exact top_unique (htop ▸ measure_mono hR)

set_option maxHeartbeats 1450000 in
private theorem exists_exterior_constant (hb : Bornology.IsBounded (Ω : Set Point))
    (ψ : H1 WholePlane) (hgrad : ∀ i, VanishesOutside (closure (Ω : Set Point)) (H1.gradient WholePlane ψ i))
    (C : exteriorComponents (Ω : Set Point)) : ∃ c : ℂ,
      (¬ Bornology.IsBounded (C : Set Point) → c = 0) ∧
      ∀ᵐ x ∂volume.restrict (C : Set Point), H1.value WholePlane ψ x = c := by
  obtain ⟨z, hz, hzC⟩ := C.property
  have hCo : IsOpen (C : Set Point) := hzC.symm ▸ (isOpen_exterior Ω).connectedComponentIn
  have hCconn : IsConnected (C : Set Point) := hzC.symm ▸ isConnected_connectedComponentIn_iff.mpr hz
  have hCsub : (C : Set Point) ⊆ exterior Ω := hzC.symm ▸ connectedComponentIn_subset _ _
  let U : Opens Point := ⟨C, hCo⟩
  let hi : U ≤ WholePlane := le_top
  let v := restrictH1 hi ψ
  have hv : H1.gradient U v = 0 := by
    apply PiLp.ext
    intro i
    rw [gradient_restrictH1, PiLp.zero_apply]
    apply Lp.ext
    filter_upwards [restrictL2_ae hi (H1.gradient WholePlane ψ i), ae_restrict_of_ae (hgrad i),
      ae_restrict_mem hCo.measurableSet, Lp.coeFn_zero ℂ 2 (volume.restrict (C : Set Point))]
      with x hx h0 hxC hz0
    exact hx.trans ((h0 (hCsub hxC)).trans hz0.symm)
  obtain ⟨c, hc⟩ := H1.ae_eq_const_of_gradient_eq_zero hCconn v hv
  refine ⟨c, fun hu => ?_, ?_⟩
  · have hmem : MemLp (fun _ : Point => c) 2 (volume.restrict (C : Set Point)) :=
      (memLp_congr_ae hc).mp (Lp.memLp (H1.value U v))
    have he := (memLp_const_iff (by norm_num) (by norm_num)).mp hmem
    have htop := volume_unbounded_exteriorComponent hb C.property hu
    simpa only [Measure.restrict_apply_univ, htop, lt_irrefl, or_false] using he
  · have hrep : (H1.value U v : Point → ℂ) =ᵐ[volume.restrict (C : Set Point)] (H1.value WholePlane ψ : Point → ℂ) := by
      rw [value_restrictH1]
      exact restrictL2_ae hi _
    exact hrep.symm.trans hc

set_option maxHeartbeats 2100000 in
/-- The restriction of a global potential with interior-supported weak
gradient has boundary data equal to one constant on each exterior component. -/
theorem exists_exterior_constants_sub_mem_H10 (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point))
    [Fintype (exteriorComponents (Ω : Set Point))] (ψ : H1 WholePlane)
    (hgrad : ∀ i, VanishesOutside (closure (Ω : Set Point)) (H1.gradient WholePlane ψ i)) :
    ∃ c : exteriorComponents (Ω : Set Point) → ℂ,
      restrictH1 (show Ω ≤ WholePlane from le_top) ψ - ∑ C, c C • χ.sobolev Ω C ∈ H10 Ω := by
  classical
  choose c hcu hcae using fun C => exists_exterior_constant hΩ.2.2.1 ψ hgrad C
  let f := ∑ C, c C • χ.sobolev WholePlane C
  let δ := ψ - f
  have hμ : ae (volume : Measure Point) ≤ ae wholePlaneMeasure := by rw [wholePlaneMeasure_eq_volume]
  have hfield (C : exteriorComponents (Ω : Set Point)) :
      (H1.value WholePlane (c C • χ.sobolev WholePlane C) : Point → ℂ) =ᵐ[wholePlaneMeasure]
        fun x => c C * (χ.cutoff C x : ℂ) := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (c C) (H1.value WholePlane (χ.sobolev WholePlane C)),
      χ.value_sobolev_ae WholePlane C] with x hx hy
    rw [hx, Pi.smul_apply, hy, smul_eq_mul]
  have hsum : (H1.value WholePlane f : Point → ℂ) =ᵐ[wholePlaneMeasure]
      fun x => ∑ C, c C * (χ.cutoff C x : ℂ) := by
    rw [show H1.value WholePlane f = ∑ C, H1.value WholePlane (c C • χ.sobolev WholePlane C) from map_sum _ _ _]
    filter_upwards [ae_all_iff.mpr hfield, Lp.coeFn_finsetSum Finset.univ
      (fun C => H1.value WholePlane (c C • χ.sobolev WholePlane C))] with x hx hy
    rw [hy, Finset.sum_apply]
    exact Finset.sum_congr rfl fun C _ => hx C
  have hψ (C : exteriorComponents (Ω : Set Point)) :
      ∀ᵐ x ∂volume, x ∈ (C : Set Point) → H1.value WholePlane ψ x = c C := by
    obtain ⟨z, hz, he⟩ := C.property
    have hC : IsOpen (C : Set Point) := he.symm ▸ (isOpen_exterior Ω).connectedComponentIn
    exact (ae_restrict_iff' hC.measurableSet).mp (hcae C)
  have hδ : VanishesOutside (closure (Ω : Set Point)) (H1.value WholePlane δ) := by
    rw [show H1.value WholePlane δ = H1.value WholePlane ψ - H1.value WholePlane f from map_sub _ _ _]
    filter_upwards [ae_all_iff.mpr hψ, hsum.filter_mono hμ,
      (Lp.coeFn_sub (H1.value WholePlane ψ) (H1.value WholePlane f)).filter_mono hμ] with x hx hs hsub
    intro hxΩ
    have hxE : x ∈ exterior (Ω : Set Point) := hxΩ
    let C : exteriorComponents (Ω : Set Point) := ⟨connectedComponentIn (exterior Ω) x, x, hxE, rfl⟩
    have hxC : x ∈ (C : Set Point) := mem_connectedComponentIn hxE
    have hB : (∑ D, c D * (χ.cutoff D x : ℂ)) = c C := by
      rw [Finset.sum_eq_single C]
      · by_cases hb : Bornology.IsBounded (C : Set Point)
        · rw [χ.inside_bounded C hb x hxC, Complex.ofReal_one, mul_one]
        · rw [hcu C hb, zero_mul]
      · intro D _ hD
        rw [χ.eq_zero_of_mem_other D C hD.symm (subset_closure hxC), Complex.ofReal_zero, mul_zero]
      · simp
    rw [hsub, Pi.sub_apply, hs, hB, hx C hxC, sub_self]
  refine ⟨c, ?_⟩
  have h := restrictH1_mem_H10_of_support_closure hΩ.2.2.1 hΩ.2.2.2 δ hδ
  simpa only [δ, f, map_sub, map_sum, map_smul, χ.restrict_sobolev] using h

end PlanarEigenvalueComparison
