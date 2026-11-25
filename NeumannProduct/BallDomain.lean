module

public import NeumannProduct.Geometry
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic

/-! # Euclidean balls are bounded connected Lipschitz domains. -/

@[expose] public noncomputable section

open Set Metric
open scoped BigOperators

namespace NeumannProduct

variable {n : ℕ}

private theorem norm_sq_tangent_add (k : Fin n) (x : Point n) :
    ‖tangent k x‖ ^ 2 + (x k) ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  change (∑ j : {j : Fin n // j ≠ k}, (x j.val) ^ 2) + (x k) ^ 2 = ∑ j, (x j) ^ 2
  rw [← Finset.subtype_univ (fun j : Fin n => j ≠ k),
    Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (fun j : Fin n => (x j) ^ 2),
    Finset.filter_ne']
  exact Finset.sum_erase_add _ _ (Finset.mem_univ k)

private def ballProfile {E : Type*} [Norm E] (R : ℝ) (y : E) : ℝ :=
  R - Real.sqrt (R ^ 2 - ‖y‖ ^ 2)

private theorem lipschitzOnWith_ballProfile {E : Type*} [NormedAddCommGroup E] {R : ℝ} (hR : 0 < R) :
    LipschitzOnWith 1 (ballProfile R : E → ℝ) (ball 0 (R / 4)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  have hu' : ‖u‖ < R / 4 := by simpa only [mem_ball, dist_zero_right] using hu
  have hv' : ‖v‖ < R / 4 := by simpa only [mem_ball, dist_zero_right] using hv
  let a := Real.sqrt (R ^ 2 - ‖u‖ ^ 2)
  let b := Real.sqrt (R ^ 2 - ‖v‖ ^ 2)
  have huSq : ‖u‖ ^ 2 ≤ (R / 4) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg u) (by positivity)).2 hu'.le
  have hvSq : ‖v‖ ^ 2 ≤ (R / 4) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg v) (by positivity)).2 hv'.le
  have ha : R / 2 ≤ a := by
    dsimp [a]
    apply Real.le_sqrt_of_sq_le
    nlinarith only [huSq, sq_nonneg R]
  have hb : R / 2 ≤ b := by
    dsimp [b]
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hvSq, sq_nonneg R]
  have ha₂ : a ^ 2 = R ^ 2 - ‖u‖ ^ 2 := Real.sq_sqrt (by nlinarith only [huSq, sq_nonneg R])
  have hb₂ : b ^ 2 = R ^ 2 - ‖v‖ ^ 2 := Real.sq_sqrt (by nlinarith only [hvSq, sq_nonneg R])
  have heq : |b - a| * (b + a) = |‖u‖ ^ 2 - ‖v‖ ^ 2| := by
    rw [← abs_of_nonneg (show 0 ≤ b + a by linarith only [ha, hb, hR]), ← abs_mul]
    congr 1
    nlinarith only [ha₂, hb₂]
  have hbnd : |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ ‖u - v‖ * (b + a) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
    apply mul_le_mul (abs_norm_sub_norm_le u v) _ (by positivity) (norm_nonneg _)
    linarith only [hu', hv', ha, hb, hR]
  have hle := le_of_mul_le_mul_right (heq.trans_le hbnd) (show 0 < b + a by linarith only [ha, hb, hR])
  rw [Real.dist_eq, dist_eq_norm]
  change |(R - a) - (R - b)| ≤ ((1 : NNReal) : ℝ) * ‖u - v‖
  simpa only [NNReal.coe_one, one_mul, show (R - a) - (R - b) = b - a by ring] using hle

/-- A ball of positive radius has Lipschitz boundary in the local graph sense. -/
theorem hasLipschitzBoundary_ball (hn : 0 < n) (c : Point n) {R : ℝ} (hR : 0 < R) :
    HasLipschitzBoundary (ball c R) := by
  intro p hp
  have hp' : ‖p - c‖ = R := by
    simpa only [mem_sphere, dist_eq_norm] using (frontier_ball_subset_sphere hp)
  let k : Fin n := ⟨0, hn⟩
  let a : Point n := EuclideanSpace.single k (-R)
  have ha : ‖a‖ = R := by
    simp [a, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hR]
  let e : Point n ≃ₗᵢ[ℝ] Point n := Submodule.reflection (ℝ ∙ ((p - c) - a))ᗮ
  have he : e (p - c) = a := Submodule.reflection_sub (hp'.trans ha.symm)
  refine ⟨e, k, R / 4, 1, ballProfile R, by positivity, ?_, lipschitzOnWith_ballProfile hR, ?_⟩
  · simp [ballProfile, Real.sqrt_sq hR.le]
  intro x hx
  let y := e (x - p)
  let z := e (x - c)
  have hz : z = y + a := by
    change e (x - c) = e (x - p) + a
    rw [← he, ← map_add]
    congr 1
    abel
  have hzk : z k = y k - R := by
    rw [hz]
    change y k + a k = _
    simp [a, sub_eq_add_neg]
  have htan : tangent k z = tangent k y := by
    ext j
    change z j.val = y j.val
    rw [hz]
    change y j.val + a j.val = y j.val
    simp [a, j.property]
  have hy : ‖y‖ < R / 4 := by simpa only [mem_ball, dist_eq_norm, y, e.norm_map] using hx
  have hyk : y k < R := by
    have h := (le_abs_self (y k)).trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y k)
    linarith only [h, hy, hR]
  have ht : ‖tangent k y‖ < R := by
    linarith only [norm_tangent_le k y, hy, hR]
  have hsqrt : (Real.sqrt (R ^ 2 - ‖tangent k y‖ ^ 2)) ^ 2 = R ^ 2 - ‖tangent k y‖ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) hR.le).mpr ht.le))
  have hnorm : ‖z‖ = ‖x - c‖ := e.norm_map _
  rw [mem_ball, dist_eq_norm, ← hnorm, ← sq_lt_sq₀ (norm_nonneg z) hR.le,
    ← norm_sq_tangent_add k z, htan, hzk]
  change ‖tangent k y‖ ^ 2 + (y k - R) ^ 2 < R ^ 2 ↔
    R - Real.sqrt (R ^ 2 - ‖tangent k y‖ ^ 2) < y k
  have hs := sq_lt_sq₀ (sub_nonneg.mpr hyk.le) (Real.sqrt_nonneg (R ^ 2 - ‖tangent k y‖ ^ 2))
  rw [hsqrt] at hs
  constructor <;> intro h
  · have h' := hs.mp (by nlinarith only [h])
    linarith only [h']
  · have h' := hs.mpr (by linarith only [h])
    nlinarith only [h']

theorem isBoundedLipschitzDomain_ball (hn : 0 < n) (c : Point n) {R : ℝ} (hR : 0 < R) :
    IsBoundedLipschitzDomain (ball c R) :=
  ⟨isOpen_ball, ⟨⟨c, mem_ball_self hR⟩, (convex_ball _ _).isPreconnected⟩,
    isBounded_ball, hasLipschitzBoundary_ball hn c hR⟩

end NeumannProduct
