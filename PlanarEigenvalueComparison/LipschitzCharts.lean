module

public import PlanarEigenvalueComparison.Domain
import NeumannProduct.Geometry
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Local geometry of a planar Lipschitz boundary -/

@[expose] public noncomputable section

open Metric Set

namespace PlanarEigenvalueComparison

theorem continuous_tangent (k : Fin 2) : Continuous (tangent k) := by
  let T : Point →ₗ[ℝ] EuclideanSpace ℝ {j : Fin 2 // j ≠ k} :=
    { toFun := tangent k
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  exact T.continuous_of_finiteDimensional

/-- The signed vertical height above a graph in the orthonormal coordinates
of a boundary chart. -/
def chartHeight (p : Point) (e : Point ≃ₗᵢ[ℝ] Point) (k : Fin 2)
    (g : EuclideanSpace ℝ {j : Fin 2 // j ≠ k} → ℝ) (x : Point) : ℝ :=
  e (x - p) k - g (tangent k (e (x - p)))

theorem continuous_chartHeight (p : Point) (e : Point ≃ₗᵢ[ℝ] Point) (k : Fin 2)
    {g : EuclideanSpace ℝ {j : Fin 2 // j ≠ k} → ℝ} (hg : Continuous g) :
    Continuous (chartHeight p e k g) := by
  have hy : Continuous (fun x : Point => e (x - p)) := e.continuous.comp (continuous_id.sub continuous_const)
  exact (((PiLp.proj 2 _ k : Point →L[ℝ] ℝ).continuous).comp hy).sub
    (hg.comp ((continuous_tangent k).comp hy))

/-- The profile in a Lipschitz chart may be taken to be globally Lipschitz,
while preserving the original boundary graph on the chart ball. -/
theorem HasLipschitzBoundary.exists_chart_with_global_profile {Ω : Set Point} (hΩ : HasLipschitzBoundary Ω)
    {p : Point} (hp : p ∈ frontier Ω) :
    ∃ (e : Point ≃ₗᵢ[ℝ] Point) (k : Fin 2) (r : ℝ) (K : NNReal)
      (g : EuclideanSpace ℝ {j : Fin 2 // j ≠ k} → ℝ),
      0 < r ∧ g 0 = 0 ∧ LipschitzWith K g ∧ ∀ x ∈ ball p r, x ∈ Ω ↔ 0 < chartHeight p e k g x := by
  obtain ⟨e, k, r, K, f, hr, hf, hLip, hchart⟩ := hΩ p hp
  obtain ⟨g, hg, heq⟩ := hLip.extend_real
  refine ⟨e, k, r, K, g, hr, (heq (mem_ball_self hr)).symm.trans hf, hg, ?_⟩
  intro x hx
  have hnorm : ‖e (x - p)‖ < r := by
    rw [e.norm_map]
    simpa only [mem_ball, dist_eq_norm] using hx
  have ht : tangent k (e (x - p)) ∈ ball 0 r := by
    rw [mem_ball, dist_zero_right]
    exact (NeumannProduct.norm_tangent_le k (e (x - p))).trans_lt hnorm
  rw [hchart x hx, heq ht]
  exact sub_pos.symm

set_option maxHeartbeats 500000 in
/-- The closure of a Lipschitz domain is locally the closed epigraph, and the
open complement of the closure is locally the strict subgraph. -/
theorem mem_closure_iff_chartHeight_nonneg {Ω : Set Point} {p x : Point} {r : ℝ}
    {e : Point ≃ₗᵢ[ℝ] Point} {k : Fin 2} {g : EuclideanSpace ℝ {j : Fin 2 // j ≠ k} → ℝ}
    (hg : Continuous g) (hchart : ∀ y ∈ ball p r, y ∈ Ω ↔ 0 < chartHeight p e k g y)
    (hx : x ∈ ball p r) : x ∈ closure Ω ↔ 0 ≤ chartHeight p e k g x := by
  constructor
  · intro hcl
    by_contra! hneg
    let U := ball p r ∩ {y | chartHeight p e k g y < 0}
    have hop : IsOpen U := isOpen_ball.inter (isOpen_lt (continuous_chartHeight p e k hg) continuous_const)
    obtain ⟨y, hy, hyΩ⟩ := _root_.mem_closure_iff.mp hcl U hop ⟨hx, hneg⟩
    exact (not_lt_of_gt hy.2) ((hchart y hy.1).mp hyΩ)
  · intro hh
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hr : dist x p < r := mem_ball.mp hx
    obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hε (sub_pos.mpr hr))
    let v := e.symm (EuclideanSpace.single k (1 : ℝ))
    let y := x + t • v
    have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.single, PiLp.norm_single]
    have hyx : y - x = t • v := by simp [y]
    have hdy : dist y x = t := by rw [dist_eq_norm, hyx, norm_smul, hv, mul_one, Real.norm_of_nonneg ht.le]
    have hy : y ∈ ball p r := by
      apply mem_ball.mpr ((dist_triangle y x p).trans_lt ?_)
      rw [hdy]
      linarith [ht'.trans_le (min_le_right ε (r - dist x p))]
    have he : e (y - p) = e (x - p) + t • EuclideanSpace.single k (1 : ℝ) := by
      rw [show y - p = (x - p) + t • v by dsimp [y]; abel]
      simp [v]
    have hhor : tangent k (e (y - p)) = tangent k (e (x - p)) := by
      ext i
      simp [tangent, he, EuclideanSpace.single, i.property]
    have hver : e (y - p) k = e (x - p) k + t := by simp [he, EuclideanSpace.single]
    have hheight : chartHeight p e k g y = chartHeight p e k g x + t := by
      unfold chartHeight
      rw [hhor, hver]
      abel
    refine ⟨y, (hchart y hy).mpr (by rw [hheight]; linarith), ?_⟩
    rw [dist_comm, hdy]
    exact ht'.trans_le (min_le_left _ _)

end PlanarEigenvalueComparison
