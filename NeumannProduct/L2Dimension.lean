module

public import NeumannProduct.WeakNeumann
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite dimension of the real `L²` space on a nonempty open set

Disjoint small balls inside one interior ball supply orthonormal families
of every finite size.
-/

@[expose] public noncomputable section

open Set Metric TopologicalSpace MeasureTheory
open scoped InnerProductSpace

namespace NeumannProduct

variable {n : ℕ}

private theorem exists_disjoint_balls (hn : 0 < n) (m : ℕ) (p : Point n) {r : ℝ} (hr : 0 < r) :
    ∃ (c : Fin m → Point n) (s : ℝ), 0 < s ∧ (∀ j, ball (c j) s ⊆ ball p r) ∧
      ∀ i j, i ≠ j → Disjoint (ball (c i) s) (ball (c j) s) := by
  let e : Point n := EuclideanSpace.single ⟨0, hn⟩ 1
  let δ : ℝ := r / (2 * ((m : ℝ) + 1))
  let t (j : Fin m) : ℝ := (j.val : ℝ) * δ
  let c (j : Fin m) : Point n := p + t j • e
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : ((m : ℝ) + 1) * δ = r / 2 := by
    have h₀ : (m : ℝ) + 1 ≠ 0 := by positivity
    dsimp [δ]
    field_simp
  have ht (j : Fin m) : 0 ≤ t j := by dsimp [t]; positivity
  have htlim (j : Fin m) : t j + δ / 4 ≤ r / 2 := by
    have hj : (j.val : ℝ) ≤ m := by exact_mod_cast j.isLt.le
    have hb := mul_le_mul_of_nonneg_right hj hδ.le
    dsimp [t]
    nlinarith only [hδr, hb, hδ]
  have hcp (j : Fin m) : dist (c j) p = t j := by
    rw [dist_eq_norm, show c j - p = t j • e by dsimp [c]; abel, norm_smul, he,
      Real.norm_eq_abs, abs_of_nonneg (ht j), mul_one]
  refine ⟨c, δ / 4, by positivity, ?_, ?_⟩
  · intro j x hx
    have hx' : dist x (c j) < δ / 4 := hx
    have htri := dist_triangle x (c j) p
    rw [hcp] at htri
    exact mem_ball.mpr (by linarith only [htri, hx', htlim j, hr])
  · intro i j hij
    apply ball_disjoint_ball
    have hdist : dist (c i) (c j) = |(i.val : ℝ) - j.val| * δ := by
      rw [dist_eq_norm, show c i - c j = (t i - t j) • e by rw [sub_smul]; dsimp [c]; abel,
        norm_smul, he, mul_one, Real.norm_eq_abs]
      simp only [t, ← sub_mul, abs_mul, abs_of_pos hδ]
    have habs : 1 ≤ |(i.val : ℝ) - j.val| := by
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
      · have hc : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt h)
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hc : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (Nat.succ_le_of_lt h)
        rw [abs_of_nonneg (by linarith)]
        linarith
    rw [hdist]
    linarith only [mul_le_mul_of_nonneg_right habs hδ.le, hδ]

theorem not_moduleFinite_L2 (hn : 0 < n) (Ω : Opens (Point n))
    (hΩ : (Ω : Set (Point n)).Nonempty) : ¬ Module.Finite ℝ (L2 Ω) := by
  intro hFinite
  have : Module.Finite ℝ (L2 Ω) := hFinite
  let m := Module.finrank ℝ (L2 Ω) + 1
  obtain ⟨p, hp⟩ := hΩ
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp Ω.isOpen p hp
  obtain ⟨c, s, hs, hcs, hdis⟩ := exists_disjoint_balls hn m p hr
  let B (j : Fin m) := ball (c j) s
  let ν : Measure (Point n) := volume.restrict (Ω : Set (Point n))
  have hB (j : Fin m) : B j ⊆ Ω := (hcs j).trans hsub
  have hM (j : Fin m) : MeasurableSet (B j) := isOpen_ball.measurableSet
  have hEq (j : Fin m) : ν (B j) = volume (B j) := by
    rw [Measure.restrict_apply (hM j), inter_eq_left.mpr (hB j)]
  have hfin (j : Fin m) : ν (B j) ≠ ⊤ := by
    rw [hEq j]
    exact measure_ball_lt_top.ne
  have hpos (j : Fin m) : 0 < ν (B j) := by
    rw [hEq j]
    exact isOpen_ball.measure_pos volume ⟨c j, mem_ball_self hs⟩
  let g (j : Fin m) : L2 Ω := indicatorConstLp 2 (hM j) (hfin j) (1 : ℝ)
  have hinner (i j : Fin m) : ⟪g i, g j⟫_ℝ = ν.real (B i ∩ B j) :=
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hM i) (hM j) (hfin i) (hfin j)
  have hne (j : Fin m) : g j ≠ 0 := by
    apply real_inner_self_pos.mp
    rw [hinner, inter_self]
    exact ENNReal.toReal_pos (hpos j).ne' (hfin j)
  let f (j : Fin m) := ‖g j‖⁻¹ • g j
  have hfnorm (j : Fin m) : ‖f j‖ = 1 := by
    have hg := norm_pos_iff.mpr (hne j)
    simp only [f, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hg.le), inv_mul_cancel₀ hg.ne']
  have horth : Orthonormal ℝ f := by
    classical
    rw [orthonormal_iff_ite]
    intro i j
    by_cases h : i = j
    · subst j
      simp [hfnorm]
    · have hz : ⟪g i, g j⟫_ℝ = 0 := by
        rw [hinner, (hdis i j h).inter_eq, measureReal_empty]
      simp [f, real_inner_smul_left, inner_smul_right, hz, h]
  have hdim := horth.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin] at hdim
  exact (Nat.not_succ_le_self _) hdim

end NeumannProduct
