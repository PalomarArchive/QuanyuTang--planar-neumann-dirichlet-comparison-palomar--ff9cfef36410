module

public import NeumannProduct.TranslationEstimate
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# The zero weak gradient on a connected open set

Mollifications are constant on balls compactly contained in the open set.
The local constants agree on overlaps, and connectedness makes them agree
throughout the domain. The proof adapts the zero-gradient argument in the
planar Neumann Pólya formalization by Quanyu Tang and Zuoqin Wang.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace Metric
open scoped BigOperators ContDiff Distributions InnerProductSpace Topology Convolution

namespace NeumannProduct

variable {n : ℕ} {Ω : Opens (Point n)}

private abbrev realSmulFlip : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip

private def reflectedBump (ρ : ContDiffBump (0 : Point n)) (x : Point n)
    (hx : closedBall x ρ.rOut ⊆ Ω) : 𝓓(Ω, ℝ) := by
  let g (t : Point n) := ρ.normed volume (x - t)
  have hzero (t : Point n) (ht : t ∉ closedBall x ρ.rOut) : g t = 0 := by
    have h : x - t ∉ tsupport (ρ.normed volume) := by
      rw [ρ.tsupport_normed_eq]
      simpa [dist_comm, dist_eq_norm] using ht
    exact image_eq_zero_of_notMem_tsupport (f := ρ.normed volume) h
  have hsup : tsupport g ⊆ closedBall x ρ.rOut :=
    closure_minimal (fun t ht => by_contra fun hc => ht (hzero t hc)) isClosed_closedBall
  exact ⟨g, ρ.contDiff_normed.comp (contDiff_const.sub contDiff_id),
    HasCompactSupport.intro (isCompact_closedBall x ρ.rOut) hzero, hsup.trans hx⟩

private theorem fderiv_reflectedBump (ρ : ContDiffBump (0 : Point n)) (x : Point n)
    (hx : closedBall x ρ.rOut ⊆ Ω) (t v : Point n) :
    fderiv ℝ (reflectedBump ρ x hx : Point n → ℝ) t v =
      -fderiv ℝ (ρ.normed volume) (x - t) v := by
  have hρ := ((ρ.contDiff_normed (μ := volume) (n := 1)).differentiable (by simp) (x - t)).hasFDerivAt
  have h := hρ.comp t ((hasFDerivAt_id t).const_sub x)
  change fderiv ℝ (ρ.normed volume ∘ (x - ·)) t v = _
  rw [h.fderiv]
  simp

private theorem integral_bump_gradient_zero (u : L2 Ω) (hu : IsWeakGradient u 0)
    (ρ : ContDiffBump (0 : Point n)) (x : Point n) (hx : closedBall x ρ.rOut ⊆ Ω) (v : Point n) :
    (∫ t, fderiv ℝ (ρ.normed volume) (x - t) v • extendZero Ω u t) = 0 := by
  let φ := reflectedBump ρ x hx
  have h := integral_extendZero_directional hu φ v
  have hzero (i : Fin n) : (∫ t in (Ω : Set (Point n)), (0 : GradientL2 Ω) i t * φ t) = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (Point n)))] with t ht
      change (0 : L2 Ω) t * φ t = 0
      simp only [ht, Pi.zero_apply, zero_mul]
  simp only [hzero, mul_zero, Finset.sum_const_zero, neg_zero, φ, fderiv_reflectedBump, mul_neg,
    integral_neg, neg_eq_zero] at h
  simpa only [smul_eq_mul, mul_comm] using h

private theorem hasFDerivAt_convolution_zero (u : L2 Ω) (hu : IsWeakGradient u 0)
    (ρ : ContDiffBump (0 : Point n)) (x : Point n) (hx : closedBall x ρ.rOut ⊆ Ω) :
    HasFDerivAt (convolution (extendZero Ω u) (ρ.normed volume) realSmulFlip volume)
      (0 : Point n →L[ℝ] ℝ) x := by
  have hU := (memLp_extendZero Ω u).locallyIntegrable (by norm_num)
  have hd := HasCompactSupport.hasFDerivAt_convolution_right realSmulFlip
    (ρ.hasCompactSupport_normed (μ := volume)) hU (ρ.contDiff_normed (n := 1)) x
  convert hd using 1
  symm
  have hint : Integrable (fun t => ContinuousLinearMap.precompR (Point n) realSmulFlip
      (extendZero Ω u t) (fderiv ℝ (ρ.normed volume) (x - t))) volume :=
    HasCompactSupport.convolutionExists_right (ContinuousLinearMap.precompR (Point n) realSmulFlip)
      ((ρ.hasCompactSupport_normed (μ := volume)).fderiv ℝ) hU
      ((ρ.contDiff_normed (n := 1)).continuous_fderiv (by simp)) x
  ext v
  rw [convolution_def, ContinuousLinearMap.integral_apply hint]
  simpa using integral_bump_gradient_zero u hu ρ x hx v

private theorem ae_const_on_ball (u : L2 Ω) (hu : IsWeakGradient u 0) {x₀ : Point n} {r : ℝ}
    (hr : 0 < r) (hsub : closedBall x₀ (2 * r) ⊆ Ω) :
    ∃ c : ℝ, ∀ᵐ z ∂(volume.restrict (ball x₀ r)), u z = c := by
  let U := extendZero Ω u
  have hU := (memLp_extendZero Ω u).locallyIntegrable (by norm_num)
  have hε (k : ℕ) : 0 < r / (k + 1) := by positivity
  let ρ (k : ℕ) : ContDiffBump (0 : Point n) :=
    ⟨r / (k + 1) / 2, r / (k + 1), by linarith [hε k], by linarith [hε k]⟩
  have hεr (k : ℕ) : r / (k + 1) ≤ r := div_le_self hr.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let conv (k : ℕ) := convolution U ((ρ k).normed volume) realSmulFlip volume
  have hconst (k : ℕ) (x : Point n) (hx : x ∈ ball x₀ r) : conv k x = conv k x₀ := by
    have hsub' (y : Point n) (hy : y ∈ ball x₀ r) : closedBall y (ρ k).rOut ⊆ Ω := by
      intro z hz
      apply hsub
      have h₁ : dist z y ≤ r / (k + 1) := hz
      have h₂ : dist y x₀ < r := hy
      show dist z x₀ ≤ 2 * r
      linarith only [dist_triangle z y x₀, h₁, h₂, hεr k]
    have hd (y : Point n) (hy : y ∈ ball x₀ r) : HasFDerivAt (conv k) (0 : Point n →L[ℝ] ℝ) y :=
      hasFDerivAt_convolution_zero u hu (ρ k) y (hsub' y hy)
    exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x₀ r).isPreconnected
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hd y hy).fderiv) hx (mem_ball_self hr)
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun k => conv k x) atTop (𝓝 (U x)) := by
    have h₀ : Tendsto (fun k => (ρ k).rOut) atTop (𝓝 0) := by
      simpa [ρ, Function.comp_def] using
        (tendsto_const_div_atTop_nhds_zero_nat r).comp (tendsto_add_atTop_nat 1)
    have hK : ∀ᶠ k in atTop, (ρ k).rOut ≤ 2 * (ρ k).rIn :=
      Eventually.of_forall fun k => by simp only [ρ]; linarith
    have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable h₀ hK hU
    filter_upwards [h] with x hx
    simpa [conv, convolution_flip, realSmulFlip] using hx
  have hlim' : ∀ᵐ x ∂volume.restrict (ball x₀ r),
      Tendsto (fun k => conv k x₀) atTop (𝓝 (u x)) := by
    filter_upwards [ae_restrict_of_ae hlim, ae_restrict_mem measurableSet_ball] with x hx hxb
    have hxU : U x = u x := indicator_of_mem
      (hsub (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hxb)) _
    rw [← hxU]
    exact hx.congr (fun k => hconst k x hxb)
  have : (ae (volume.restrict (ball x₀ r))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]
    exact (isOpen_ball.measure_pos volume ⟨x₀, mem_ball_self hr⟩).ne'
  obtain ⟨x₁, hx₁⟩ := hlim'.exists
  exact ⟨u x₁, hlim'.mono fun _ hx => tendsto_nhds_unique hx hx₁⟩

private theorem eq_of_ae_const_inter {f : Point n → ℝ} {B B' : Set (Point n)}
    (hB : IsOpen B) (hB' : IsOpen B') (hne : (B ∩ B').Nonempty) {c c' : ℝ}
    (h : ∀ᵐ x ∂volume.restrict B, f x = c) (h' : ∀ᵐ x ∂volume.restrict B', f x = c') : c = c' := by
  by_contra hcc
  have h₁ := ae_restrict_of_ae_restrict_of_subset (inter_subset_left (s := B) (t := B')) h
  have h₂ := ae_restrict_of_ae_restrict_of_subset (inter_subset_right (s := B) (t := B')) h'
  have h₃ : ∀ᵐ x ∂volume.restrict (B ∩ B'), False := by
    filter_upwards [h₁, h₂] with x hx hx' using hcc (hx.symm.trans hx')
  rw [ae_iff, Measure.restrict_apply' (hB.inter hB').measurableSet] at h₃
  simp only [not_false_eq_true, Set.ofPred_true, univ_inter] at h₃
  exact ((hB.inter hB').measure_pos volume hne).ne' h₃

private theorem ae_const_of_locally_const (hΩ : IsConnected (Ω : Set (Point n))) (f : Point n → ℝ)
    (hloc : ∀ x ∈ Ω, ∃ r > 0, ball x r ⊆ Ω ∧ ∃ c : ℝ, ∀ᵐ z ∂volume.restrict (ball x r), f z = c) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (Point n)), f x = c := by
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  obtain ⟨r₀, hr₀, hb₀, c₀, hc₀⟩ := hloc x₀ hx₀
  have hopen (P : Set (Point n) → Prop) (hP : ∀ B B', B' ⊆ B → P B → P B') :
      IsOpen {x | ∃ r > 0, ball x r ⊆ Ω ∧ P (ball x r)} := by
    rw [Metric.isOpen_iff]
    rintro x ⟨r, hr, hb, hPx⟩
    refine ⟨r, hr, fun y hy => ?_⟩
    have hs : 0 < r - dist y x := sub_pos.mpr (mem_ball.mp hy)
    have hsub : ball y (r - dist y x) ⊆ ball x r := ball_subset_ball' (by linarith)
    exact ⟨_, hs, hsub.trans hb, hP _ _ hsub hPx⟩
  let S := {x | ∃ r > 0, ball x r ⊆ Ω ∧ ∀ᵐ z ∂volume.restrict (ball x r), f z = c₀}
  let T := {x | ∃ r > 0, ball x r ⊆ Ω ∧
    ∃ c ≠ c₀, ∀ᵐ z ∂volume.restrict (ball x r), f z = c}
  have hS : IsOpen S := hopen (fun B => ∀ᵐ z ∂volume.restrict B, f z = c₀)
    (fun _ _ h hB => ae_restrict_of_ae_restrict_of_subset h hB)
  have hT : IsOpen T := hopen (fun B => ∃ c ≠ c₀, ∀ᵐ z ∂volume.restrict B, f z = c)
    (fun _ _ h ⟨c, hc, hB⟩ => ⟨c, hc, ae_restrict_of_ae_restrict_of_subset h hB⟩)
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro x ⟨r, hr, -, h₁⟩ ⟨s, hs, -, c, hc, h₂⟩
    exact hc (eq_of_ae_const_inter isOpen_ball isOpen_ball ⟨x, mem_ball_self hs, mem_ball_self hr⟩ h₂ h₁)
  have hcover : (Ω : Set (Point n)) ⊆ S ∪ T := by
    intro x hx
    obtain ⟨r, hr, hb, c, hc⟩ := hloc x hx
    by_cases h : c = c₀
    · exact Or.inl ⟨r, hr, hb, h ▸ hc⟩
    · exact Or.inr ⟨r, hr, hb, c, h, hc⟩
  have hΩS : (Ω : Set (Point n)) ⊆ S := IsPreconnected.subset_left_of_subset_union hS hT hdisj hcover
    ⟨x₀, hx₀, r₀, hr₀, hb₀, hc₀⟩ hΩ.isPreconnected
  have hΩS' : ∀ x ∈ Ω, ∃ r > 0, ball x r ⊆ Ω ∧
      ∀ᵐ z ∂volume.restrict (ball x r), f z = c₀ := hΩS
  choose! rad hrad hradb hradc using hΩS'
  obtain ⟨I, hIc, hI⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : (Ω : Set (Point n)) => ball x.val (rad x)) (fun _ => isOpen_ball)
  have hΩeq : (Ω : Set (Point n)) = ⋃ x ∈ I, ball x.val (rad x) := by
    rw [hI]
    apply Subset.antisymm
    · intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hrad x hx)⟩
    · exact iUnion_subset fun x => hradb x x.2
  refine ⟨c₀, ?_⟩
  rw [hΩeq, ae_restrict_biUnion_iff _ hIc]
  exact fun x _ => hradc x x.2

/-- A real `H¹` function with zero distributional gradient is constant almost everywhere
on a connected open set. -/
theorem ae_const_of_weakGradient_zero (hΩ : IsConnected (Ω : Set (Point n))) (u : L2 Ω)
    (hu : IsWeakGradient u 0) : ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (Point n)), u x = c := by
  refine ae_const_of_locally_const hΩ _ fun x hx => ?_
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  refine ⟨ε / 3, by positivity, (ball_subset_ball (by linarith)).trans hb, ?_⟩
  exact ae_const_on_ball u hu (by positivity) ((closedBall_subset_ball (by linarith)).trans hb)

end NeumannProduct
