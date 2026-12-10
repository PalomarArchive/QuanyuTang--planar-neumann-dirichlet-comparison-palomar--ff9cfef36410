module

public import PlanarEigenvalueComparison.LipschitzCharts
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! # Interior and exterior neighborhoods in flattened Lipschitz charts -/

@[expose] public noncomputable section

open Metric Set

namespace PlanarEigenvalueComparison

private def splitCoordinate (k : Fin 2) :
    Point ≃ₗ[ℝ] (EuclideanSpace ℝ {j : Fin 2 // j ≠ k} × ℝ) where
  toFun x := (tangent k x, x k)
  invFun z := WithLp.toLp 2 (fun i => if h : i = k then z.2 else z.1 ⟨i, h⟩)
  left_inv x := by
    ext i
    by_cases hi : i = k
    · subst i
      simp
    · simp [tangent, hi]
  right_inv z := by
    apply Prod.ext
    · ext i
      simp [tangent, i.property]
    · simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def chartMotion (p : Point) (e : Point ≃ₗᵢ[ℝ] Point) : Point ≃ₜ Point where
  toFun x := e (x - p)
  invFun z := e.symm z + p
  left_inv x := by simp
  right_inv z := by simp
  continuous_toFun := e.continuous.comp (continuous_id.sub continuous_const)
  continuous_invFun := e.symm.continuous.add continuous_const

private def flattenProduct {X : Type*} [TopologicalSpace X] (g : X → ℝ) (hg : Continuous g) :
    (X × ℝ) ≃ₜ (X × ℝ) where
  toFun z := (z.1, z.2 - g z.1)
  invFun z := (z.1, z.2 + g z.1)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hg.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hg.comp continuous_fst))

private def flattenChart (p : Point) (e : Point ≃ₗᵢ[ℝ] Point) (k : Fin 2)
    (g : EuclideanSpace ℝ {j : Fin 2 // j ≠ k} → ℝ) (hg : Continuous g) :
    Point ≃ₜ (EuclideanSpace ℝ {j : Fin 2 // j ≠ k} × ℝ) :=
  ((chartMotion p e).trans (splitCoordinate k).toContinuousLinearEquiv.toHomeomorph).trans
    (flattenProduct g hg)

private theorem isConnected_lower_half_ball {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {δ : ℝ} (hδ : 0 < δ) : IsConnected (ball (0 : X × ℝ) δ ∩ {z | z.2 < 0}) := by
  have heq : ball (0 : X × ℝ) δ ∩ {z | z.2 < 0} = ball (0 : X) δ ×ˢ Ioo (-δ) 0 := by
    rw [show (0 : X × ℝ) = (0, 0) from rfl, ← ball_prod_same, Real.ball_eq_Ioo]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioo, Set.mem_ofPred_eq, zero_sub, zero_add]
    constructor
    · rintro ⟨⟨h₁, h₂, _⟩, h₃⟩
      exact ⟨h₁, h₂, h₃⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨⟨h₁, h₂, h₃.trans hδ⟩, h₃⟩
  rw [heq]
  exact (isConnected_ball hδ).prod (isConnected_Ioo (neg_lt_zero.mpr hδ))

private theorem isConnected_upper_half_ball {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {δ : ℝ} (hδ : 0 < δ) : IsConnected (ball (0 : X × ℝ) δ ∩ {z | 0 < z.2}) := by
  have heq : ball (0 : X × ℝ) δ ∩ {z | 0 < z.2} = ball (0 : X) δ ×ˢ Ioo 0 δ := by
    rw [show (0 : X × ℝ) = (0, 0) from rfl, ← ball_prod_same, Real.ball_eq_Ioo]
    ext z
    simp only [mem_inter_iff, mem_prod, mem_Ioo, mem_ofPred_eq, zero_sub, zero_add]
    constructor
    · rintro ⟨⟨h₁, _, h₃⟩, h₂⟩
      exact ⟨h₁, h₂, h₃⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨⟨h₁, (neg_lt_zero.mpr hδ).trans h₂, h₃⟩, h₂⟩
  rw [heq]
  exact (isConnected_ball hδ).prod (isConnected_Ioo hδ)

private theorem exists_flattened_chart_ball (p : Point) (e : Point ≃ₗᵢ[ℝ] Point) (k : Fin 2)
    (g : EuclideanSpace ℝ {j : Fin 2 // j ≠ k} → ℝ) (hg : Continuous g) (hg₀ : g 0 = 0)
    {r : ℝ} (hr : 0 < r) :
    let Φ := flattenChart p e k g hg
    Φ p = 0 ∧ ∃ δ : ℝ, 0 < δ ∧ Φ.symm '' ball 0 δ ⊆ ball p r := by
  let Φ := flattenChart p e k g hg
  have hΦp : Φ p = 0 := by
    have ht : tangent k (0 : Point) = 0 := by ext i; simp [tangent]
    change (tangent k (e (p - p)), chartHeight p e k g p) = (0, 0)
    simp [chartHeight, ht, hg₀]
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (Φ.isOpenMap (ball p r) isOpen_ball) 0
    ⟨p, mem_ball_self hr, hΦp⟩
  refine ⟨hΦp, δ, hδ, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨y, hy, rfl⟩ := hsub hz
  change Φ.symm (Φ y) ∈ ball p r
  rwa [Φ.symm_apply_apply]

set_option maxHeartbeats 650000 in
/-- A Lipschitz open set is connected within a sufficiently small open
neighborhood of each boundary point. -/
theorem HasLipschitzBoundary.exists_connected_interior_neighborhood {Ω : Set Point}
    (hΩ : HasLipschitzBoundary Ω) {p : Point} (hp : p ∈ frontier Ω) :
    ∃ U : Set Point, IsOpen U ∧ p ∈ U ∧ IsConnected (U ∩ Ω) := by
  obtain ⟨e, k, r, K, g, hr, hg₀, hg, hchart⟩ := hΩ.exists_chart_with_global_profile hp
  let Φ := flattenChart p e k g hg.continuous
  have hΦ (x : Point) : (Φ x).2 = chartHeight p e k g x := rfl
  obtain ⟨hΦp, δ, hδ, hUb⟩ := exists_flattened_chart_ball p e k g hg.continuous hg₀ hr
  let B := ball (0 : EuclideanSpace ℝ {j : Fin 2 // j ≠ k} × ℝ) δ
  let U := Φ.symm '' B
  have hlocal (z : EuclideanSpace ℝ {j : Fin 2 // j ≠ k} × ℝ) (hz : z ∈ B) :
      Φ.symm z ∈ Ω ↔ 0 < z.2 := by
    have hx : Φ.symm z ∈ ball p r := hUb ⟨z, hz, rfl⟩
    have heq : chartHeight p e k g (Φ.symm z) = z.2 :=
      (hΦ _).symm.trans (congrArg Prod.snd (Φ.apply_symm_apply z))
    exact (hchart _ hx).trans (by rw [heq])
  have hint : U ∩ Ω = Φ.symm '' (B ∩ {z | 0 < z.2}) := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      exact ⟨z, ⟨hz, (hlocal z hz).mp hx⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hpos⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, (hlocal z hz).mpr hpos⟩
  refine ⟨U, Φ.symm.isOpenMap _ isOpen_ball, ⟨0, mem_ball_self hδ, ?_⟩, ?_⟩
  · rw [← hΦp, Φ.symm_apply_apply]
  · rw [hint]
    exact (isConnected_upper_half_ball hδ).image Φ.symm Φ.symm.continuous.continuousOn

set_option maxHeartbeats 650000 in
/-- Every boundary point has an open neighborhood in which the open
exterior of a Lipschitz domain is connected. -/
theorem HasLipschitzBoundary.exists_connected_exterior_neighborhood {Ω : Set Point}
    (hΩ : HasLipschitzBoundary Ω) {p : Point} (hp : p ∈ frontier Ω) :
    ∃ U : Set Point, IsOpen U ∧ p ∈ U ∧ IsConnected (U ∩ (closure Ω)ᶜ) := by
  obtain ⟨e, k, r, K, g, hr, hg₀, hg, hchart⟩ := hΩ.exists_chart_with_global_profile hp
  let Φ := flattenChart p e k g hg.continuous
  have hΦ (x : Point) : (Φ x).2 = chartHeight p e k g x := rfl
  obtain ⟨hΦp, δ, hδ, hUb⟩ := exists_flattened_chart_ball p e k g hg.continuous hg₀ hr
  let B := ball (0 : EuclideanSpace ℝ {j : Fin 2 // j ≠ k} × ℝ) δ
  let U := Φ.symm '' B
  have hext : U ∩ (closure Ω)ᶜ = Φ.symm '' (B ∩ {z | z.2 < 0}) := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, he⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      have hx : Φ.symm z ∈ ball p r := hUb ⟨z, hz, rfl⟩
      have hneg := not_le.mp (fun hn => he ((mem_closure_iff_chartHeight_nonneg hg.continuous hchart hx).mpr hn))
      rw [← hΦ, Φ.apply_symm_apply] at hneg
      exact hneg
    · rintro ⟨z, hz, rfl⟩
      have hU : Φ.symm z ∈ U := ⟨z, hz.1, rfl⟩
      refine ⟨hU, fun hcl => ?_⟩
      have hn := (mem_closure_iff_chartHeight_nonneg hg.continuous hchart (hUb hU)).mp hcl
      rw [← hΦ, Φ.apply_symm_apply] at hn
      exact (not_lt_of_ge hn) hz.2
  refine ⟨U, Φ.symm.isOpenMap _ isOpen_ball, ⟨0, mem_ball_self hδ, ?_⟩, ?_⟩
  · rw [← hΦp, Φ.symm_apply_apply]
  · rw [hext]
    exact (isConnected_lower_half_ball hδ).image Φ.symm Φ.symm.continuous.continuousOn

end PlanarEigenvalueComparison
