module

public import NeumannProduct.Geometry
import Mathlib.Tactic

/-!
# An inward shift cover of a bounded Lipschitz domain

A small family of translations can be used for mollification on each piece of
the cover. Near a boundary point the translations lie in a ball about a vector
in the inward direction of the Lipschitz chart. The same geometric method is
used for the planar Neumann problem in `RequestProject/LipschitzCover.lean`
of Quanyu Tang and Zuoqin Wang's Lean formalization of the planar Neumann Pólya
inequality.
-/

@[expose] public noncomputable section

open Set Metric

namespace NeumannProduct

variable {n : ℕ}

/-- There are arbitrarily small balls of shifts that preserve the indicated segments in `Ω`. -/
def HasInwardShifts (Ω W : Set (Point n)) : Prop :=
  ∀ ε > 0, ∃ (a : Point n) (r : ℝ), 0 < r ∧ ‖a‖ + r ≤ ε ∧
    ∀ t ∈ W, ∀ z ∈ closedBall a r, ∀ s ∈ Icc (0 : ℝ) 1, t - s • z ∈ Ω

private theorem chart_inward_shifts {Ω : Set (Point n)} {p : Point n}
    {e : Point n ≃ₗᵢ[ℝ] Point n} {k : Fin n} {r : ℝ} {K : NNReal}
    {g : EuclideanSpace ℝ {j : Fin n // j ≠ k} → ℝ}
    (hr : 0 < r) (hLip : LipschitzOnWith K g (ball 0 r))
    (hchart : ∀ x ∈ ball p r, x ∈ Ω ↔ g (tangent k (e (x - p))) < (e (x - p)) k) :
    HasInwardShifts Ω (Ω ∩ ball p (r / 2)) := by
  intro ε hε
  let δ := min (ε / 2) (r / 4)
  let w := δ / (2 * ((K : ℝ) + 1))
  let v : Point n := EuclideanSpace.single k (-δ)
  let a : Point n := e.symm v
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hw : 0 < w := by dsimp [w]; positivity
  have hK : 0 ≤ (K : ℝ) := K.2
  have hδr : δ ≤ r / 4 := min_le_right _ _
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hwn : ((K : ℝ) + 1) * w = δ / 2 := by
    have hd : (K : ℝ) + 1 ≠ 0 := by positivity
    dsimp [w]
    field_simp
  have hwδ : w ≤ δ / 2 := by linarith only [hwn, mul_nonneg hK hw.le]
  have ha : ‖a‖ = δ := by
    simp only [a, e.symm.norm_map, v, EuclideanSpace.single, PiLp.norm_single,
      Real.norm_eq_abs, abs_neg, abs_of_pos hδ]
  refine ⟨a, w, hw, by linarith only [ha, hwδ, hδε, hε], ?_⟩
  intro t ht z hz s hs
  have hzt : ‖z - a‖ ≤ w := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hzbound : ‖z‖ ≤ w + δ := calc
    ‖z‖ = ‖(z - a) + a‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - a‖ + ‖a‖ := norm_add_le _ _
    _ ≤ w + δ := by linarith only [hzt, ha]
  have htnorm : ‖t - p‖ < r / 2 := by simpa only [mem_ball, dist_eq_norm] using ht.2
  let q := t - s • z
  have hqnorm : ‖q - p‖ < r := by
    have hsbound : ‖s • z‖ ≤ ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg z) hs.2
    have htriangle : ‖q - p‖ ≤ ‖t - p‖ + ‖s • z‖ := by
      change ‖t - s • z - p‖ ≤ _
      rw [sub_right_comm]
      exact norm_sub_le _ _
    linarith only [htriangle, htnorm, hsbound, hzbound, hwδ, hδr, hr]
  let Y := e (t - p)
  let W := e (z - a)
  let Y' := e (q - p)
  have hW : ‖W‖ ≤ w := by simpa only [W, e.norm_map] using hzt
  have hWk : |W k| ≤ ‖W‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le W k
  have hzk : |W k| ≤ w := hWk.trans hW
  have hez : e z = W + v := by
    simp only [W, a, map_sub, e.apply_symm_apply, sub_add_cancel]
  have hYeq : Y' = Y - s • (W + v) := by
    change e (t - s • z - p) = _
    rw [sub_right_comm t, map_sub, map_smul, hez]
  have hYk : Y' k = Y k + s * (δ - W k) := by
    rw [hYeq]
    change Y k - s * (W k + v k) = _
    simp [v, EuclideanSpace.single]
    ring
  have hYtan : tangent k Y' - tangent k Y = -(s • tangent k W) := by
    ext j
    change Y' j.val - Y j.val = -(s * W j.val)
    rw [hYeq]
    change Y j.val - s * (W j.val + v j.val) - Y j.val = _
    have hvk : v j.val = 0 := by simp [v, EuclideanSpace.single, j.property]
    rw [hvk]
    ring
  have htball : t ∈ ball p r := mem_ball.mpr (by rw [dist_eq_norm]; linarith only [htnorm, hr])
  have hqball : q ∈ ball p r := mem_ball.mpr (by rwa [dist_eq_norm])
  have hY : tangent k Y ∈ ball 0 r := by
    rw [mem_ball, dist_zero_right]
    exact (norm_tangent_le k Y).trans_lt (by simpa only [Y, e.norm_map] using (by linarith : ‖t - p‖ < r))
  have hY' : tangent k Y' ∈ ball 0 r := by
    rw [mem_ball, dist_zero_right]
    exact (norm_tangent_le k Y').trans_lt (by simpa only [Y', e.norm_map] using hqnorm)
  have hgraph : g (tangent k Y) < Y k := (hchart t htball).1 ht.1
  have hΔ : g (tangent k Y') - g (tangent k Y) ≤ (K : ℝ) * (s * w) := by
    have hdist := hLip.dist_le_mul _ hY' _ hY
    rw [Real.dist_eq, dist_eq_norm, hYtan, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at hdist
    exact (le_abs_self _).trans (hdist.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((norm_tangent_le k W).trans hW) hs.1) hK))
  have hkstep : (K : ℝ) * (s * w) ≤ s * (δ - W k) := by
    have h : (K : ℝ) * w ≤ δ - W k := by linarith only [hwn, (le_abs_self (W k)).trans hzk, hδ]
    simpa only [mul_left_comm (K : ℝ) s] using mul_le_mul_of_nonneg_left h hs.1
  apply (hchart q hqball).2
  change g (tangent k Y') < Y' k
  rw [hYk]
  linarith only [hgraph, hΔ, hkstep]

private theorem interior_inward_shifts {Ω : Set (Point n)} {p : Point n} {r : ℝ}
    (hr : 0 < r) (hp : ball p r ⊆ Ω) : HasInwardShifts Ω (Ω ∩ ball p (r / 2)) := by
  intro ε hε
  let δ := min ε (r / 4)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ ≤ r / 4 := min_le_right _ _
  refine ⟨0, δ, hδ, by simpa only [norm_zero, zero_add] using min_le_left ε (r / 4), ?_⟩
  intro t ht z hz s hs
  have ht₁ : ‖t - p‖ < r / 2 := by simpa only [mem_ball, dist_eq_norm] using ht.2
  have hz₁ : ‖z‖ ≤ δ := by simpa only [mem_closedBall, dist_zero_right] using hz
  have hsz : ‖s • z‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg z) hs.2
  apply hp
  rw [mem_ball, dist_eq_norm, sub_right_comm]
  linarith only [norm_sub_le (t - p) (s • z), ht₁, hz₁, hsz, hδr, hr]

private theorem exists_shift_neighborhood {Ω : Set (Point n)} (ho : IsOpen Ω)
    (hL : HasLipschitzBoundary Ω) {p : Point n} (hp : p ∈ closure Ω) :
    ∃ U : Set (Point n), IsOpen U ∧ p ∈ U ∧ HasInwardShifts Ω (Ω ∩ U) := by
  by_cases h : p ∈ Ω
  · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho p h
    exact ⟨ball p (r / 2), isOpen_ball, mem_ball_self (by positivity), interior_inward_shifts hr hsub⟩
  · have hbd : p ∈ frontier Ω := by rw [frontier, ho.interior_eq]; exact ⟨hp, h⟩
    obtain ⟨e, k, r, K, g, hr, _, hLip, hchart⟩ := hL p hbd
    exact ⟨ball p (r / 2), isOpen_ball, mem_ball_self (by positivity), chart_inward_shifts hr hLip hchart⟩

/-- Every bounded open Lipschitz set has a finite cover by pieces that admit inward shifts. -/
theorem exists_finite_inward_shift_cover {Ω : Set (Point n)} (ho : IsOpen Ω)
    (hL : HasLipschitzBoundary Ω) (hb : Bornology.IsBounded Ω) :
    ∃ (m : ℕ) (W : Fin m → Set (Point n)), (∀ j, IsOpen (W j)) ∧ (⋃ j, W j) = Ω ∧
      ∀ j, HasInwardShifts Ω (W j) := by
  classical
  choose U hUo hUp hUs using fun p : closure Ω => exists_shift_neighborhood ho hL p.property
  have hU : closure Ω ⊆ ⋃ p, U p := fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hUp ⟨p, hp⟩⟩
  obtain ⟨s, hs⟩ := hb.isCompact_closure.elim_finite_subcover U hUo hU
  let e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let W (j : Fin s.card) := Ω ∩ U (e.symm j).val
  refine ⟨s.card, W, fun j => ho.inter (hUo _), ?_, fun j => hUs _⟩
  apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
  intro x hx
  obtain ⟨p, hp⟩ := mem_iUnion.mp (hs (subset_closure hx))
  obtain ⟨hps, hxp⟩ := mem_iUnion.mp hp
  refine mem_iUnion.mpr ⟨e ⟨p, hps⟩, hx, ?_⟩
  simpa only [e.symm_apply_apply] using hxp

/-- Retain the neighborhoods of the closure in an inward shift cover. -/
theorem exists_finite_inward_neighborhood_cover {Ω : Set (Point n)} (ho : IsOpen Ω)
    (hL : HasLipschitzBoundary Ω) (hb : Bornology.IsBounded Ω) :
    ∃ (m : ℕ) (U : Fin m → Set (Point n)), (∀ j, IsOpen (U j)) ∧
      (closure Ω ⊆ ⋃ j, U j) ∧ ∀ j, HasInwardShifts Ω (Ω ∩ U j) := by
  classical
  choose U hUo hUp hUs using fun p : closure Ω => exists_shift_neighborhood ho hL p.property
  have hU : closure Ω ⊆ ⋃ p, U p := fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hUp ⟨p, hp⟩⟩
  obtain ⟨s, hs⟩ := hb.isCompact_closure.elim_finite_subcover U hUo hU
  let e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  refine ⟨s.card, fun j => U (e.symm j).val, fun j => hUo (e.symm j).val, ?_, fun j => hUs (e.symm j).val⟩
  intro x hx
  obtain ⟨p, hp⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hps, hxp⟩ := mem_iUnion.mp hp
  exact mem_iUnion.mpr ⟨e ⟨p, hps⟩, by simpa only [e.symm_apply_apply] using hxp⟩

end NeumannProduct
