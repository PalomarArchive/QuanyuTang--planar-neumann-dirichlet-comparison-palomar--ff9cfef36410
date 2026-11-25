module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic

/-!
# Lipschitz domains and equality almost everywhere

In the equality case, a null symmetric difference with an open ball implies
equality as sets. The local Lipschitz graph gives an open exterior cone at
each boundary point.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace NeumannProduct

/-- The real Euclidean space with `n` coordinates and its Euclidean norm. -/
abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The coordinates in the hyperplane orthogonal to the `k`-th coordinate direction. -/
def tangent {n : ℕ} (k : Fin n) (x : Point n) : EuclideanSpace ℝ {j : Fin n // j ≠ k} :=
  WithLp.toLp 2 (fun j => x j.val)

theorem norm_tangent_le {n : ℕ} (k : Fin n) (x : Point n) : ‖tangent k x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  change (∑ j : {j : Fin n // j ≠ k}, (x j.val) ^ 2) ≤ ∑ j, (x j) ^ 2
  rw [← Finset.subtype_univ (fun j : Fin n => j ≠ k),
    Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (fun j : Fin n => (x j) ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => sq_nonneg _

private theorem continuous_tangent {n : ℕ} (k : Fin n) : Continuous (tangent k) := by
  let T : Point n →ₗ[ℝ] EuclideanSpace ℝ {j : Fin n // j ≠ k} :=
    { toFun := tangent k
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  exact T.continuous_of_finiteDimensional

/-- Locally at each boundary point, an orthogonal coordinate system centered at that
point puts the open set above the graph of a Lipschitz function. The comparison is
on a ball centered at the boundary point. The profile need only be Lipschitz on the
horizontal ball of the same radius. -/
def HasLipschitzBoundary {n : ℕ} (Ω : Set (Point n)) : Prop :=
  ∀ p ∈ frontier Ω,
    ∃ (e : Point n ≃ₗᵢ[ℝ] Point n) (k : Fin n) (r : ℝ) (K : NNReal)
      (g : EuclideanSpace ℝ {j : Fin n // j ≠ k} → ℝ),
      0 < r ∧ g 0 = 0 ∧ LipschitzOnWith K g (Metric.ball 0 r) ∧
      ∀ x ∈ Metric.ball p r, x ∈ Ω ↔ g (tangent k (e (x - p))) < (e (x - p)) k

/-- The geometric hypotheses on the domain of the weak Neumann problem. `IsConnected`
includes nonemptiness. -/
def IsBoundedLipschitzDomain {n : ℕ} (Ω : Set (Point n)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ HasLipschitzBoundary Ω

theorem HasLipschitzBoundary.interior_closure_eq {n : ℕ} {Ω : Set (Point n)}
    (hΩ : HasLipschitzBoundary Ω) (ho : IsOpen Ω) : interior (closure Ω) = Ω := by
  apply Subset.antisymm _ ho.subset_interior_closure
  intro p hp
  by_contra hnot
  have hpbd : p ∈ frontier Ω := by rw [frontier, ho.interior_eq]; exact ⟨interior_subset hp, hnot⟩
  obtain ⟨e, k, r, K, g, hr, hg, hLip, hchart⟩ := hΩ p hpbd
  let y (x : Point n) := e (x - p)
  let C : Set (Point n) := Metric.ball p r ∩ {x | y x k < -(K : ℝ) * ‖tangent k (y x)‖}
  have hcy : Continuous y := e.continuous.comp (continuous_id.sub continuous_const)
  have hc₁ : Continuous (fun x => y x k) := ((PiLp.proj 2 _ k : Point n →L[ℝ] ℝ).continuous).comp hcy
  have hc₂ : Continuous (fun x => -(K : ℝ) * ‖tangent k (y x)‖) :=
    continuous_const.mul ((continuous_tangent k).comp hcy).norm
  have hCopen : IsOpen C := Metric.isOpen_ball.inter (isOpen_lt hc₁ hc₂)
  have hC : C ⊆ Ωᶜ := by
    intro x hx hxΩ
    have hxball : x ∈ Metric.ball p r := hx.1
    have hxnorm : ‖x - p‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hxball
    have hyt : tangent k (y x) ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (norm_tangent_le k (y x)).trans_lt (by simpa only [y, e.norm_map] using hxnorm)
    have hl := hLip.dist_le_mul _ hyt _ (Metric.mem_ball_self hr)
    rw [hg, Real.dist_eq, sub_zero, dist_zero_right] at hl
    have hge : -(K : ℝ) * ‖tangent k (y x)‖ ≤ g (tangent k (y x)) := by
      linarith only [hl, neg_le_abs (g (tangent k (y x)))]
    have hlt : y x k < -(K : ℝ) * ‖tangent k (y x)‖ := hx.2
    exact (not_lt_of_ge (hlt.le.trans hge)) ((hchart x hxball).1 hxΩ)
  have hclosed : closure Ω ⊆ Cᶜ :=
    closure_minimal (fun _ hxΩ hxC => hC hxC hxΩ) hCopen.isClosed_compl
  obtain ⟨ε, hε, hεball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let δ := min ε r / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ < r := by dsimp [δ]; linarith only [min_le_right ε r, hr]
  have hδε : δ < ε := by dsimp [δ]; linarith only [min_le_left ε r, hε]
  let v : Point n := EuclideanSpace.single k (-δ)
  let x : Point n := e.symm v + p
  have hyx : y x = v := by simp [y, x]
  have hdx : dist x p = δ := by
    rw [dist_eq_norm, ← e.norm_map]
    change ‖y x‖ = δ
    rw [hyx]
    simp only [v, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_neg, abs_of_pos hδ]
  have htx : tangent k v = 0 := by
    ext j
    change v j.val = 0
    simp [v, EuclideanSpace.single, j.property]
  have hxc : x ∈ C := by
    refine ⟨Metric.mem_ball.mpr (by simpa only [hdx] using hδr), ?_⟩
    change y x k < -(K : ℝ) * ‖tangent k (y x)‖
    simpa [hyx, htx, v, EuclideanSpace.single, PiLp.single_apply] using hδ
  have hxcl : x ∈ closure Ω :=
    interior_subset (hεball (Metric.mem_ball.mpr (by simpa only [hdx] using hδε)))
  exact hclosed hxcl hxc

private theorem closure_subset_of_sdiff_null {n : ℕ} {Ω U : Set (Point n)}
    (hΩ : IsOpen Ω) (hnull : volume (Ω \ U) = 0) : closure Ω ⊆ closure U := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hxc
  have hsubset : Ω \ closure U ⊆ Ω \ U := fun _ h => ⟨h.1, fun hu => h.2 (subset_closure hu)⟩
  exact ((hΩ.sdiff isClosed_closure).measure_ne_zero volume ⟨x, hx, hxc⟩)
    (measure_mono_null hsubset hnull)

open scoped symmDiff in
/-- A Lipschitz open set whose symmetric difference with a positive-radius ball has zero
Lebesgue measure is exactly that open ball. -/
theorem eq_ball_of_measure_symmDiff_eq_zero {n : ℕ} {Ω : Set (Point n)} {p : Point n} {r : ℝ}
    (ho : IsOpen Ω) (hL : HasLipschitzBoundary Ω) (hr : 0 < r)
    (hnull : volume (Ω ∆ Metric.ball p r) = 0) : Ω = Metric.ball p r := by
  obtain ⟨h₁, h₂⟩ := ae_eq_set.mp (measure_symmDiff_eq_zero_iff.mp hnull)
  have heq : closure Ω = closure (Metric.ball p r) := Subset.antisymm
    (closure_subset_of_sdiff_null ho h₁) (closure_subset_of_sdiff_null Metric.isOpen_ball h₂)
  rw [← hL.interior_closure_eq ho, heq, closure_ball p hr.ne', interior_closedBall p hr.ne']

end NeumannProduct
