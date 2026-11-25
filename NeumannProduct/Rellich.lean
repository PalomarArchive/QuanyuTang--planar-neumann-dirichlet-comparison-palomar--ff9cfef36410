module

public import NeumannProduct.LipschitzCover
public import NeumannProduct.Mollifier
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Tactic

/-!
# Rellich compactness for bounded Lipschitz domains

For an arbitrary accuracy, smooth functions approximate the Sobolev unit ball
on the pieces of a finite inward-shift cover. The piecewise approximants have
relatively compact range by Arzelà–Ascoli. The assembly of the pieces adapts
the corresponding argument in the planar Neumann Pólya formalization.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped Topology ContDiff ENNReal BigOperators

namespace NeumannProduct

variable {n : ℕ}

private def partPiece {m : ℕ} (W : Fin m → Set (Point n)) (j : Fin m) : Set (Point n) :=
  W j \ ⋃ (i : Fin m) (_ : i < j), W i

private lemma measurableSet_partPiece {m : ℕ} {W : Fin m → Set (Point n)} (hW : ∀ j, MeasurableSet (W j))
    (j : Fin m) : MeasurableSet (partPiece W j) :=
  (hW j).diff (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hW i)

private lemma mem_partPiece_unique {m : ℕ} (W : Fin m → Set (Point n)) {x : Point n} {i j : Fin m}
    (hi : x ∈ partPiece W i) (hj : x ∈ partPiece W j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (mem_iUnion₂.mpr ⟨i, h, hi.1⟩) hj.2
  · exact h
  · exact absurd (mem_iUnion₂.mpr ⟨j, h, hj.1⟩) hi.2

private lemma exists_mem_partPiece {m : ℕ} (W : Fin m → Set (Point n)) {x : Point n} (hx : x ∈ ⋃ j, W j) :
    ∃ j, x ∈ partPiece W j := by
  classical
  have hne : (Finset.univ.filter fun j => x ∈ W j).Nonempty := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact ⟨j, by simp [hj]⟩
  set j0 := (Finset.univ.filter fun j => x ∈ W j).min' hne
  have hj0 : x ∈ W j0 := by
    have := Finset.min'_mem _ hne
    simpa using this
  refine ⟨j0, hj0, ?_⟩
  simp only [mem_iUnion, not_exists]
  intro i hi hxi
  have : j0 ≤ i := Finset.min'_le _ i (by simp [hxi])
  exact absurd hi (not_lt.mpr this)

private lemma sum_indicator_partPiece {m : ℕ} (W : Fin m → Set (Point n)) (h : Point n → ℝ) {x : Point n}
    (hx : x ∈ ⋃ j, W j) : ∑ j, (partPiece W j).indicator h x = h x := by
  obtain ⟨j, hj⟩ := exists_mem_partPiece W hx
  rw [Finset.sum_eq_single j]
  · simp [hj]
  · intro i _ hij
    have : x ∉ partPiece W i := fun hi => hij (mem_partPiece_unique W hi hj)
    simp [this]
  · simp

open Classical in
/-- Extension by zero of a bounded continuous function on `K`. -/
private def extBCF {K : Set (Point n)} (f : BoundedContinuousFunction K ℝ) : Point n → ℝ :=
  fun x => if h : x ∈ K then f ⟨x, h⟩ else 0

private lemma norm_extBCF_le {K : Set (Point n)} (f : BoundedContinuousFunction K ℝ) (x : Point n) :
    ‖extBCF f x‖ ≤ ‖f‖ := by
  unfold extBCF
  split_ifs with h
  · exact f.norm_coe_le_norm _
  · simp

private lemma extBCF_sub {K : Set (Point n)} (f f' : BoundedContinuousFunction K ℝ) (x : Point n) :
    extBCF f x - extBCF f' x = extBCF (f - f') x := by
  unfold extBCF
  split_ifs with h <;> simp

private lemma aestronglyMeasurable_extBCF {K : Set (Point n)} (hK : IsClosed K) {Ω : Set (Point n)} (hΩK : Ω ⊆ K)
    (f : BoundedContinuousFunction K ℝ) :
    AEStronglyMeasurable (extBCF f) (volume.restrict Ω) := by
  have hc : ContinuousOn (extBCF f) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict (extBCF f) = f := by
      funext x
      change extBCF f x = f x
      simp [extBCF, x.property]
    rw [this]; exact f.continuous
  exact (hc.aestronglyMeasurable hK.measurableSet).mono_measure (Measure.restrict_mono hΩK le_rfl)

/-- The combination `∑_j 1_{Q_j} f_j` of bounded continuous functions as an element of
`L²(Ω)`. -/
private lemma memLp_sum_piece {Ω K : Set (Point n)} (hK : IsClosed K) (hΩK : Ω ⊆ K) (hΩ : volume Ω ≠ ⊤)
    {m : ℕ} {Q : Fin m → Set (Point n)} (hQ : ∀ j, MeasurableSet (Q j))
    (f : Fin m → BoundedContinuousFunction K ℝ) :
    MemLp (fun x => ∑ j, (Q j).indicator (extBCF (f j)) x) 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ
  refine memLp_finsetSum _ fun j _ => ?_
  refine MemLp.of_bound ((aestronglyMeasurable_extBCF hK hΩK (f j)).indicator (hQ j)) ‖f j‖
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Q j
  · simp only [hx, indicator_of_mem]; exact norm_extBCF_le _ _
  · simp [hx]

/-- The map `(f_j)_j ↦ ∑_j 1_{Q_j} f_j` into `L²(Ω)`. -/
private def pieceMap {Ω K : Set (Point n)} (hK : IsClosed K) (hΩK : Ω ⊆ K) (hΩ : volume Ω ≠ ⊤)
    {m : ℕ} {Q : Fin m → Set (Point n)} (hQ : ∀ j, MeasurableSet (Q j))
    (f : Fin m → BoundedContinuousFunction K ℝ) : MeasureTheory.Lp ℝ 2 (volume.restrict Ω) :=
  (memLp_sum_piece hK hΩK hΩ hQ f).toLp _

private lemma continuous_pieceMap {Ω K : Set (Point n)} (hK : IsClosed K) (hΩK : Ω ⊆ K) (hΩ : volume Ω ≠ ⊤)
    {m : ℕ} {Q : Fin m → Set (Point n)} (hQ : ∀ j, MeasurableSet (Q j)) :
    Continuous (pieceMap hK hΩK hΩ hQ) := by
  set κ : NNReal := ⟨(volume Ω).toReal ^ (1 / 2 : ℝ) * m, by positivity⟩
  refine (LipschitzWith.of_dist_le_mul (K := κ) fun f f' => ?_).continuous
  rw [dist_eq_norm, pieceMap, pieceMap, ← MemLp.toLp_sub, Lp.norm_toLp]
  have hb : ∀ x, ‖(fun x => ∑ j, (Q j).indicator (extBCF (f j)) x) x -
      (fun x => ∑ j, (Q j).indicator (extBCF (f' j)) x) x‖ ≤ m * dist f f' := by
    intro x
    simp only
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j, ‖(Q j).indicator (extBCF (f j)) x - (Q j).indicator (extBCF (f' j)) x‖ ≤
        dist f f' := by
      intro j
      by_cases hx : x ∈ Q j
      · simp only [hx, indicator_of_mem, extBCF_sub]
        refine (norm_extBCF_le _ _).trans ?_
        rw [← dist_eq_norm]; exact dist_le_pi_dist f f' j
      · simp [hx, dist_nonneg]
    calc _ ≤ ∑ j : Fin m, dist f f' := Finset.sum_le_sum fun j _ => this j
      _ = m * dist f f' := by simp
  have := eLpNorm_le_of_ae_bound (μ := volume.restrict Ω) (p := 2)
    (((memLp_sum_piece hK hΩK hΩ hQ f).sub (memLp_sum_piece hK hΩK hΩ hQ f')).aestronglyMeasurable)
    (Eventually.of_forall hb)
  rw [Measure.restrict_apply_univ] at this
  calc _ ≤ ((volume Ω) ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal (m * dist f f')).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hΩ)
          ENNReal.ofReal_ne_top) this
    _ = κ * dist f f' := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow]
        change (volume Ω).toReal ^ (ENNReal.toReal 2)⁻¹ * (m * dist f f') =
          ((volume Ω).toReal ^ (1 / 2 : ℝ) * m) * dist f f'
        norm_num
        ring

private lemma mollify_eq_flip (ρ : Point n → ℝ) (U : Point n → ℝ) (x : Point n) :
    mollify ρ U x = ∫ t, ρ (x - t) • U t := by
  rw [mollify, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply]
  rw [← integral_sub_left_eq_self (fun t => ρ t • U (x - t)) (μ := volume) x]
  simp

/-- Uniform bounds for mollifications: `|ρ ⋆ U| ≤ M ‖U‖₁` and `ρ ⋆ U` is `L ‖U‖₁`-Lipschitz. -/
private lemma mollify_bounds {ρ : Point n → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρs : HasCompactSupport ρ) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ ∀ U : Point n → ℝ, Integrable U →
      (∀ x, ‖mollify ρ U x‖ ≤ M * ∫ t, ‖U t‖) ∧
      (∀ x y, ‖mollify ρ U x - mollify ρ U y‖ ≤ L * (∫ t, ‖U t‖) * ‖x - y‖) := by
  obtain ⟨M, hM⟩ := hρs.exists_bound_of_continuous hρ.continuous
  obtain ⟨L, hL⟩ := hρ.lipschitzWith_of_hasCompactSupport hρs (by simp)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M, L, hM0, L.2, fun U hU => ⟨fun x => ?_, fun x y => ?_⟩⟩
  · rw [mollify_eq_flip]
    calc ‖∫ t, ρ (x - t) • U t‖ ≤ ∫ t, M * ‖U t‖ := by
          refine norm_integral_le_of_norm_le (hU.norm.const_mul M)
            (Eventually.of_forall fun t => ?_)
          rw [norm_smul]; gcongr; exact hM _
      _ = M * ∫ t, ‖U t‖ := integral_const_mul _ _
  · rw [mollify_eq_flip, mollify_eq_flip]
    have hi : ∀ z, Integrable (fun t => ρ (z - t) • U t) := fun z =>
      (hU.norm.const_mul M).mono' ((hρ.continuous.comp (continuous_const.sub continuous_id)
        ).aestronglyMeasurable.smul hU.aestronglyMeasurable)
        (Eventually.of_forall fun t => by rw [norm_smul]; gcongr; exact hM _)
    rw [← integral_sub (hi x) (hi y)]
    calc ‖∫ t, (ρ (x - t) • U t - ρ (y - t) • U t)‖ ≤ ∫ t, (L * ‖x - y‖) * ‖U t‖ := by
          refine norm_integral_le_of_norm_le (hU.norm.const_mul _)
            (Eventually.of_forall fun t => ?_)
          rw [← sub_smul, norm_smul]
          gcongr
          have := hL.dist_le_mul (x - t) (y - t)
          simpa [dist_eq_norm] using this
      _ = L * (∫ t, ‖U t‖) * ‖x - y‖ := by rw [integral_const_mul]; ring

/-- `‖U‖₁ ≤ |Ω|^{1/2} ‖u‖` for the extension by zero. -/
private lemma integral_norm_extZero_le {Ω : Opens (Point n)} (hΩf : volume (Ω : Set (Point n)) ≠ ⊤)
    (u : L2 Ω) : Integrable (extendZero Ω u) ∧
      ∫ t, ‖extendZero Ω u t‖ ≤ (volume (Ω : Set (Point n))).toReal ^ (1 / 2 : ℝ) * ‖u‖ := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Point n))) := isFiniteMeasure_restrict.mpr hΩf
  have hu1 : Integrable (fun x => u x) (volume.restrict (Ω : Set (Point n))) := (Lp.memLp u).integrable one_le_two
  refine ⟨integrable_extendZero hΩf u, ?_⟩
  have heq : ∫ t, ‖extendZero Ω u t‖ = ∫ t in (Ω : Set (Point n)), ‖u t‖ := by
    rw [← integral_indicator Ω.isOpen.measurableSet]
    congr 1; ext t; by_cases ht : t ∈ Ω <;> simp [extendZero, ht]
  rw [heq]
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (Ω : Set (Point n)))
    (p := 1) (q := 2) (by norm_num) (Lp.memLp u).aestronglyMeasurable
  rw [Measure.restrict_apply_univ] at h1
  have h2 : eLpNorm (fun x => u x) 1 (volume.restrict (Ω : Set (Point n))) = ENNReal.ofReal (∫ t in (Ω : Set (Point n)), ‖u t‖) := by
    rw [(memLp_one_iff_integrable.mpr hu1).eLpNorm_eq_integral_rpow_norm (by norm_num)
      (by norm_num)]
    simp
  rw [h2] at h1
  have hnn : 0 ≤ ∫ t in (Ω : Set (Point n)), ‖u t‖ := integral_nonneg fun _ => norm_nonneg _
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp u).eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hΩf)) h1
  rw [ENNReal.toReal_ofReal hnn, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at this
  rw [Lp.norm_def]
  norm_num at this ⊢
  linarith

/-- **Arzelà–Ascoli** for uniformly bounded, uniformly Lipschitz sequences on a compact set. -/
private lemma isCompact_closure_range_bcf {K : Set (Point n)} [CompactSpace K] {ι : Type*} (F : ι → BoundedContinuousFunction K ℝ)
    (B L : ℝ) (hB : ∀ n x, ‖F n x‖ ≤ B) (hL : ∀ n x y, ‖F n x - F n y‖ ≤ L * dist x y) :
    IsCompact (closure (range F)) := by
  refine BoundedContinuousFunction.arzela_ascoli (closedBall 0 B) (isCompact_closedBall 0 B)
    (range F) ?_ ?_
  · rintro _ x ⟨n, rfl⟩
    simpa using hB n x
  · refine Metric.equicontinuous_of_continuity_modulus (fun d => L * d) ?_ _ ?_
    · simpa using (tendsto_id (x := 𝓝 (0:ℝ))).const_mul L
    · rintro x y ⟨_, n, rfl⟩
      rw [dist_eq_norm]; exact hL n x y


private theorem totallyBounded_of_compact_approximation {X : Type*} [MetricSpace X] {B : Set X}
    (h : ∀ ε > 0, ∃ S : Set X, IsCompact S ∧ ∀ x ∈ B, ∃ y ∈ S, dist x y ≤ ε) :
    TotallyBounded B := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨S, hS, hSB⟩ := h (ε / 3) (by positivity)
  obtain ⟨t, ht, htS⟩ := Metric.totallyBounded_iff.mp hS.totallyBounded (ε / 3) (by positivity)
  refine ⟨t, ht, fun x hx => ?_⟩
  obtain ⟨y, hyS, hy⟩ := hSB x hx
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (htS hyS)
  refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
  rw [mem_ball] at hyz ⊢
  linarith [dist_triangle x y z]

set_option maxHeartbeats 1200000 in
/-- The embedding from the real weak Sobolev space to L² is a compact operator
on a bounded open set with Lipschitz boundary. -/
theorem H1Graph.isCompactOperator_value (Ω : Opens (Point n))
    (hb : Bornology.IsBounded (Ω : Set (Point n)))
    (hLip : HasLipschitzBoundary (Ω : Set (Point n))) :
    IsCompactOperator (H1Graph.value Ω) := by
  classical
  let S := (Ω : Set (Point n))
  have hΩm := Ω.isOpen.measurableSet
  have hΩf : volume S ≠ ⊤ := hb.measure_lt_top.ne
  obtain ⟨m, W, hWo, hcov, hshift⟩ := exists_finite_inward_shift_cover Ω.isOpen hLip hb
  have hWΩ (j : Fin m) : W j ⊆ S := by
    change W j ⊆ (Ω : Set (Point n))
    rw [← hcov]
    exact subset_iUnion W j
  let V (j : Fin m) : Opens (Point n) := ⟨W j, hWo j⟩
  let K := closure S
  have : CompactSpace K := isCompact_iff_compactSpace.mp hb.isCompact_closure
  have hKcl : IsClosed K := isClosed_closure
  have hΩK : S ⊆ K := subset_closure
  let Q := partPiece W
  have hQm : ∀ j, MeasurableSet (Q j) := measurableSet_partPiece fun j => (hWo j).measurableSet
  let B := ball (0 : H1Graph Ω) 1
  change IsCompactOperator (H1Graph.value Ω).toLinearMap
  apply (isCompactOperator_iff_isCompact_closure_image_ball (H1Graph.value Ω).toLinearMap zero_lt_one).mpr
  change IsCompact (closure (H1Graph.value Ω '' B))
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  refine totallyBounded_of_compact_approximation fun ε hε => ?_
  let η := ε / ((m + 1) * (n + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  choose a r hr hηj hseg using fun j => hshift j η hη
  let bump (j : Fin m) : ContDiffBump (a j) := ⟨r j / 2, r j, by linarith [hr j], by linarith [hr j]⟩
  let ρ (j : Fin m) : Point n → ℝ := (bump j).normed volume
  have hρd (j : Fin m) : ContDiff ℝ (⊤ : ℕ∞) (ρ j) := (bump j).contDiff_normed
  have hρs (j : Fin m) : HasCompactSupport (ρ j) := (bump j).hasCompactSupport_normed
  have hρt (j : Fin m) : tsupport (ρ j) = closedBall (a j) (r j) := (bump j).tsupport_normed_eq
  choose M L hM0 hL0 hML using fun j => mollify_bounds (hρd j) (hρs j)
  let u (v : B) := H1Graph.value Ω v.val
  let grad (v : B) := H1Graph.gradient Ω v.val
  have hnorm (v : B) : ‖v.val‖ < 1 := by
    have hv : dist v.val 0 < 1 := v.property
    rwa [dist_zero_right] at hv
  have hu (v : B) : ‖u v‖ ≤ 1 := (WithLp.norm_fst_le (L2 Ω) v.val.val).trans (hnorm v).le
  have hg (v : B) (i : Fin n) : ‖grad v i‖ ≤ 1 :=
    (PiLp.norm_apply_le (grad v) i).trans ((WithLp.norm_snd_le (L2 Ω) v.val.val).trans (hnorm v).le)
  let U (v : B) := extendZero Ω (u v)
  have hUi (v : B) : Integrable (U v) := integrable_extendZero hΩf _
  let I₀ := (volume S).toReal ^ (1 / 2 : ℝ)
  have hUI (v : B) : ∫ t, ‖U v t‖ ≤ I₀ :=
    (integral_norm_extZero_le hΩf (u v)).2.trans (mul_le_of_le_one_right (by positivity) (hu v))
  have hmc (j : Fin m) (v : B) : Continuous (mollify (ρ j) (U v)) :=
    (hρs j).continuous_convolution_left _ (hρd j).continuous (hUi v).locallyIntegrable
  let F (v : B) (j : Fin m) : BoundedContinuousFunction K ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => mollify (ρ j) (U v) x, (hmc j v).comp continuous_subtype_val⟩
  have hFa (v : B) (j : Fin m) (x : K) : F v j x = mollify (ρ j) (U v) x := rfl
  let A : Set (Fin m → BoundedContinuousFunction K ℝ) :=
    Set.pi univ (fun j => closure (range fun v => F v j))
  have hA : IsCompact A := by
    refine isCompact_univ_pi fun j => isCompact_closure_range_bcf _ (M j * I₀) (L j * I₀) ?_ ?_
    · intro v x
      rw [hFa v j x]
      exact ((hML j (U v) (hUi v)).1 x).trans (mul_le_mul_of_nonneg_left (hUI v) (hM0 j))
    · intro v x y
      rw [hFa v j x, hFa v j y]
      refine ((hML j (U v) (hUi v)).2 x y).trans ?_
      rw [Subtype.dist_eq, dist_eq_norm]
      gcongr
      · exact hL0 j
      exact hUI v
  let P := pieceMap hKcl hΩK hΩf hQm
  refine ⟨P '' A, hA.image (continuous_pieceMap hKcl hΩK hΩf hQm), ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  let w : B := ⟨v, hv⟩
  refine ⟨P (F w), ⟨F w, fun j _ => subset_closure ⟨w, rfl⟩, rfl⟩, ?_⟩
  change dist (u w) (P (F w)) ≤ ε
  let D (j : Fin m) := (Q j).indicator (fun x => U w x - mollify (ρ j) (U w) x)
  have hest (j : Fin m) : eLpNorm (D j) 2 volume ≤ ENNReal.ofReal (η * n) := by
    have hR (z : Point n) (hz : z ∈ tsupport (ρ j)) : ‖z‖ ≤ η := by
      rw [hρt j, mem_closedBall, dist_eq_norm] at hz
      linarith only [norm_sub_norm_le z (a j), hz, hηj j]
    obtain ⟨e, he, hle⟩ := approximation_on_open (W := V j)
      (show IsWeakGradient (u w) (grad w) from w.val.property) hΩf
      (hb.subset (hWΩ j)) (hρd j).continuous (hρs j) (fun z => (bump j).nonneg_normed z)
      (bump j).integral_normed hη.le hR
      (fun t ht z hz s hs => hseg j t ht z (by rwa [hρt j] at hz) s hs)
    have hgrad : ∑ i, ‖grad w i‖ ≤ (n : ℝ) := by
      simpa using (Finset.sum_le_sum fun i _ => hg w i : ∑ i : Fin n, ‖grad w i‖ ≤ ∑ _ : Fin n, (1 : ℝ))
    rw [show D j = (Q j).indicator (fun x => U w x - mollify (ρ j) (U w) x) from rfl,
      eLpNorm_indicator_eq_eLpNorm_restrict (hQm j).nullMeasurableSet]
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (sdiff_subset : Q j ⊆ W j))).trans ?_
    have he' : (fun x => U w x - mollify (ρ j) (U w) x) =ᵐ[volume.restrict (V j : Set (Point n))]
        (fun x => e x) := he.mono fun _ hx => hx.symm
    rw [show W j = (V j : Set (Point n)) from rfl, eLpNorm_congr_ae he', ← Lp.enorm_def]
    exact (ofReal_norm e).symm.le.trans
      (ENNReal.ofReal_le_ofReal (hle.trans (mul_le_mul_of_nonneg_left hgrad hη.le)))
  have hae : (fun x => (u w - P (F w) : L2 Ω) x) =ᵐ[volume.restrict S] ∑ j, D j := by
    filter_upwards [Lp.coeFn_sub (u w) (P (F w)), (memLp_sum_piece hKcl hΩK hΩf hQm (F w)).coeFn_toLp,
      ae_restrict_mem hΩm] with x h₁ h₂ hx
    rw [h₁, Pi.sub_apply, show P (F w) x = _ from h₂, Finset.sum_apply]
    have hux : u w x = U w x := (indicator_of_mem (show x ∈ (Ω : Set (Point n)) from hx) _).symm
    have hext (j : Fin m) : extBCF (F w j) x = mollify (ρ j) (U w) x := by
      simp [extBCF, hΩK hx, hFa]
    rw [hux]
    conv_lhs => rw [← sum_indicator_partPiece W (U w) (hcov.symm ▸ hx)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hxq : x ∈ partPiece W j
    · simp [D, Q, hxq, hext j]
    · simp [D, Q, hxq]
  rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hae]
  have hsum : eLpNorm (∑ j, D j) 2 (volume.restrict S) ≤ ENNReal.ofReal (m * (η * n)) := by
    calc
      _ ≤ eLpNorm (∑ j, D j) 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ ∑ j, eLpNorm (D j) 2 volume := by
        exact eLpNorm_sum_le (by norm_num)
      _ ≤ ∑ _ : Fin m, ENNReal.ofReal (η * n) := Finset.sum_le_sum fun j _ => hest j
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hmn : (m : ℝ) * n ≤ (m + 1) * (n + 1) := by
    gcongr <;> linarith
  calc
    (m : ℝ) * (η * n) = η * ((m : ℝ) * n) := by ring
    _ ≤ η * ((m + 1) * (n + 1)) := mul_le_mul_of_nonneg_left hmn hη.le
    _ = ε := by dsimp [η]; field_simp

end NeumannProduct

