module

public import PlanarEigenvalueComparison.GlobalApproximation
public import PlanarEigenvalueComparison.SobolevMultiplier
import NeumannProduct.LipschitzCover
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # The Dirichlet Sobolev space as a support condition on the plane -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Manifold Pointwise

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

set_option maxHeartbeats 1300000 in
private theorem exists_inward_smoothing {W K : Set Point} (hW : IsOpen W)
    (hK : K ⊆ closure (Ω : Set Point) ∩ W) (hshift : NeumannProduct.HasInwardShifts (Ω : Set Point) ((Ω : Set Point) ∩ W))
    {δ : ℝ} (hδ : 0 < δ) : ∃ ρ : Point → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧ HasCompactSupport ρ ∧
      (∀ z, 0 ≤ ρ z) ∧ (∫ z, ρ z) = 1 ∧ tsupport ρ ⊆ ball 0 δ ∧ K + tsupport ρ ⊆ (Ω : Set Point) := by
  obtain ⟨a, r, hr, ha, hs⟩ := hshift (δ / 2) (by positivity)
  let b : ContDiffBump (-a) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let ρ := b.normed (volume : Measure Point)
  have hρ : tsupport ρ = closedBall (-a) (r / 2) := b.tsupport_normed_eq
  refine ⟨ρ, b.contDiff_normed, b.hasCompactSupport_normed, b.nonneg_normed, b.integral_normed, ?_, ?_⟩
  · rw [hρ]
    intro z hz
    have hz' : ‖z - (-a)‖ ≤ r / 2 := by rwa [mem_closedBall, dist_eq_norm] at hz
    have hz'' : ‖z‖ ≤ r / 2 + ‖a‖ := by
      have htriangle : ‖z‖ ≤ ‖z - (-a)‖ + ‖a‖ := by
        simpa only [sub_add_cancel, norm_neg] using norm_add_le (z - (-a)) (-a)
      exact htriangle.trans (add_le_add hz' le_rfl)
    rw [mem_ball, dist_zero_right]
    linarith
  · rw [hρ]
    rintro x ⟨y, hy, z, hz, rfl⟩
    obtain ⟨y', hy', hyΩ⟩ := _root_.mem_closure_iff.mp (hK hy).1 (W ∩ ball y (r / 2))
      (hW.inter isOpen_ball) ⟨(hK hy).2, mem_ball_self (by positivity)⟩
    let w := y' - y - z
    have hclose : ‖y' - y‖ < r / 2 := by simpa only [mem_ball, dist_eq_norm] using hy'.2
    have hza : ‖-z - a‖ ≤ r / 2 := by
      rw [show -z - a = -(z - (-a)) by abel, norm_neg]
      simpa only [mem_closedBall, dist_eq_norm] using hz
    have hw : w ∈ closedBall a r := by
      rw [mem_closedBall, dist_eq_norm, show w - a = (y' - y) + (-z - a) by dsimp [w]; abel]
      exact (norm_add_le _ _).trans (by linarith)
    have hyw := hs y' ⟨hyΩ, hy'.1⟩ w hw 1 (right_mem_Icc.mpr zero_le_one)
    rw [one_smul, show y' - w = y + z by dsimp [w]; abel] at hyw
    exact hyw

set_option maxHeartbeats 2450000 in
/-- A global Sobolev function that vanishes almost everywhere outside the
closure of a bounded Lipschitz open set restricts to its Dirichlet form domain. -/
theorem restrictH1_mem_H10_of_support_closure (hb : Bornology.IsBounded (Ω : Set Point))
    (hLip : HasLipschitzBoundary (Ω : Set Point)) (u : H1 WholePlane)
    (hu : VanishesOutside (closure (Ω : Set Point)) (H1.value WholePlane u)) :
    restrictH1 (show Ω ≤ WholePlane from le_top) u ∈ H10 Ω := by
  classical
  obtain ⟨m, W, hWo, hWcov, hW⟩ := NeumannProduct.exists_finite_inward_neighborhood_cover Ω.isOpen hLip hb
  obtain ⟨R, _, hR⟩ := hb.isCompact_closure.isBounded.subset_ball_lt 0 (0 : Point)
  let O (i : Fin m) := W i ∩ ball 0 R
  have hO (i : Fin m) : IsOpen (O i) := (hWo i).inter isOpen_ball
  have hOc : closure (Ω : Set Point) ⊆ ⋃ i, O i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hWcov hx)
    exact mem_iUnion.mpr ⟨i, hi, hR hx⟩
  obtain ⟨P, hP⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, Point)) isClosed_closure O hO hOc
  let a (i : Fin m) (x : Point) := P i x
  have ha (i : Fin m) : ContDiff ℝ (⊤ : ℕ∞) (a i) := (P i).contMDiff.contDiff
  have hac (i : Fin m) : HasCompactSupport (a i) :=
    (isCompact_closedBall (0 : Point) R).of_isClosed_subset (isClosed_tsupport _)
      ((hP i).trans (inter_subset_right.trans ball_subset_closedBall))
  have haSum (x : Point) (hx : x ∈ closure (Ω : Set Point)) : ∑ i, a i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using P.sum_eq_one hx
  let T (i : Fin m) : H1 WholePlane := mulRealH1 (ha i) (realSobolevCoefficientBound_of_compactSupport (ha i) (hac i)) u
  let K (i : Fin m) := closure (Ω : Set Point) ∩ tsupport (a i)
  have hK (i : Fin m) : IsCompact (K i) := hb.isCompact_closure.of_isClosed_subset
    (isClosed_closure.inter (isClosed_tsupport _)) inter_subset_left
  have hμ : ae (volume : Measure Point) = ae wholePlaneMeasure := congrArg ae wholePlaneMeasure_eq_volume.symm
  have he (i : Fin m) : (H1.value WholePlane (T i) : Point → ℂ) =ᵐ[wholePlaneMeasure]
      fun x => (a i x : ℂ) * H1.value WholePlane u x := value_mulRealH1 _ _ u
  have hT (i : Fin m) : VanishesOutside (K i) (H1.value WholePlane (T i)) := by
    filter_upwards [(he i).filter_mono hμ.le, hu] with x hx hu₀
    intro hxK
    by_cases hxΩ : x ∈ closure (Ω : Set Point)
    · have hza : x ∉ tsupport (a i) := fun h => hxK ⟨hxΩ, h⟩
      simp [hx, image_eq_zero_of_notMem_tsupport hza]
    · simp [hx, hu₀ hxΩ]
  let hinc : Ω ≤ WholePlane := le_top
  have hDir (i : Fin m) : restrictH1 hinc (T i) ∈ H10 Ω := by
    apply restrictH1_mem_H10_of_inward_smoothing (hK i) (T i) (hT i)
    intro δ hδ
    have hsub : K i ⊆ closure (Ω : Set Point) ∩ W i := fun _ hx => ⟨hx.1, (hP i hx.2).1⟩
    exact exists_inward_smoothing (hWo i) hsub (hW i) hδ
  have hSum : (∑ i, T i) = u := by
    apply H1.value_injective WholePlane
    rw [map_sum]
    apply Lp.ext
    have hAll := ae_all_iff.mpr he
    filter_upwards [hAll, Lp.coeFn_finsetSum Finset.univ (fun i => H1.value WholePlane (T i)),
      hu.filter_mono hμ.symm.le] with x hx hsum hu₀
    rw [hsum, Finset.sum_apply]
    simp_rw [hx]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum]
    by_cases hcl : x ∈ closure (Ω : Set Point)
    · rw [haSum x hcl, Complex.ofReal_one, one_mul]
    · rw [hu₀ hcl, mul_zero]
  rw [← hSum, map_sum]
  exact Submodule.sum_mem _ (fun i _ => hDir i)

end PlanarEigenvalueComparison
