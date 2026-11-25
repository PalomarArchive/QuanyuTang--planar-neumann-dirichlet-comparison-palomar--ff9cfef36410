module

public import PlanarEigenvalueComparison.GlobalSupport
public import PlanarEigenvalueComparison.MollifierApproximation
import Mathlib.Tactic.Linarith

/-! # Approximating supported Sobolev functions by inward smoothings -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Pointwise

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

private theorem restrictL2_averageGlobalL2_ae {ρ : Point → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρc : HasCompactSupport ρ) {K : Set Point} (hK : IsCompact K)
    {v : L2 WholePlane} (hv : VanishesOutside K v) :
    restrictL2 (show Ω ≤ WholePlane from le_top) (averageGlobalL2 ρ v) =ᵐ[volume.restrict (Ω : Set Point)]
      smoothConvolution ρ v := by
  have hc : HasCompactSupport (smoothConvolution ρ v) :=
    (hK.add hρc).of_isClosed_subset (isClosed_tsupport _) (tsupport_smoothConvolution_subset hρc hK hv)
  have hm := (contDiff_smoothConvolution hρ hρc v).continuous.memLp_of_hasCompactSupport (p := 2)
    (μ := wholePlaneMeasure) hc
  rw [averageGlobalL2_eq_convolution_toLp hρ.continuous hρc (hv.integrable hK) hm]
  exact (restrictL2_ae le_top (hm.toLp _)).trans (ae_restrict_of_ae_restrict_of_subset le_top hm.coeFn_toLp)

private theorem norm_sq_sobolev (v : H1 Ω) : ‖v‖ ^ 2 = ‖H1.value Ω v‖ ^ 2 + ∑ i : Fin 2, ‖H1.gradient Ω v i‖ ^ 2 := by
  change ‖(v : SobolevAmbient Ω)‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖H1.value Ω v‖ ^ 2 + ‖H1.gradient Ω v‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]

set_option maxHeartbeats 2200000 in
/-- A supported global Sobolev function has zero Dirichlet trace if every
sufficiently small smoothing can be chosen to move its support inside the open set. -/
theorem restrictH1_mem_H10_of_inward_smoothing {K : Set Point} (hK : IsCompact K) (u : H1 WholePlane)
    (hu : VanishesOutside K (H1.value WholePlane u))
    (hsmooth : ∀ δ > 0, ∃ ρ : Point → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧ HasCompactSupport ρ ∧
      (∀ a, 0 ≤ ρ a) ∧ (∫ a, ρ a) = 1 ∧ tsupport ρ ⊆ ball 0 δ ∧ K + tsupport ρ ⊆ (Ω : Set Point)) :
    restrictH1 (show Ω ≤ WholePlane from le_top) u ∈ H10 Ω := by
  let hΩ : Ω ≤ WholePlane := le_top
  let U := restrictH1 hΩ u
  let v := H1.value WholePlane u
  let g (i : Fin 2) := H1.gradient WholePlane u i
  have hg (i : Fin 2) : VanishesOutside K (g i) := hu.gradient hK.isClosed i
  change U ∈ closure (Submodule.span ℂ (range (H1.ofTest (Ω := Ω))) : Set (H1 Ω))
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let A (z : Point) := ‖translateGlobalL2 z v - v‖ + ∑ i : Fin 2, ‖translateGlobalL2 z (g i) - g i‖
  have hA : Continuous A := ((continuous_translateGlobalL2 v).sub continuous_const).norm.add
    (continuous_finsetSum _ fun i _ => ((continuous_translateGlobalL2 (g i)).sub continuous_const).norm)
  have hA₀ : A (0 : Point) < ε / 4 := by
    dsimp only [A]
    rw [Fin.sum_univ_two, translateGlobalL2_zero v, translateGlobalL2_zero (g 0), translateGlobalL2_zero (g 1)]
    simpa only [sub_self, norm_zero, zero_add] using div_pos hε (by norm_num : (0 : ℝ) < 4)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt hA continuous_const).mem_nhds hA₀)
  obtain ⟨ρ, hρ, hρc, hρ₀, hρ₁, hρδ, hρin⟩ := hsmooth δ hδ
  have hV (z : Point) : ‖translateGlobalL2 z v - v‖ ≤ A z :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hG (z : Point) (i : Fin 2) : ‖translateGlobalL2 z (g i) - g i‖ ≤ A z := by
    calc
      _ ≤ ∑ j : Fin 2, ‖translateGlobalL2 z (g j) - g j‖ :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      _ ≤ A z := le_add_of_nonneg_left (norm_nonneg _)
  have hAV : ‖averageGlobalL2 ρ v - v‖ ≤ ε / 4 := norm_averageGlobalL2_sub_le hρ.continuous hρc hρ₀ hρ₁ v
    (fun z hz => (hV z).trans (show A z < ε / 4 from hball (hρδ hz)).le)
  have hAG (i : Fin 2) : ‖averageGlobalL2 ρ (g i) - g i‖ ≤ ε / 4 :=
    norm_averageGlobalL2_sub_le hρ.continuous hρc hρ₀ hρ₁ (g i)
      (fun z hz => (hG z i).trans (show A z < ε / 4 from hball (hρδ hz)).le)
  let f := smoothConvolution ρ v
  have hfc : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_smoothConvolution hρ hρc v
  have hfs : tsupport f ⊆ K + tsupport ρ := tsupport_smoothConvolution_subset hρc hK hu
  let φ : 𝓓(Ω, ℂ) := ⟨f, hfc, (hK.add hρc).of_isClosed_subset (isClosed_tsupport _) hfs, hfs.trans hρin⟩
  let W := H1.ofTest φ
  have hval : H1.value Ω W = restrictL2 hΩ (averageGlobalL2 ρ v) := by
    apply Lp.ext
    have hφ : (H1.value Ω W : Point → ℂ) =ᵐ[volume.restrict (Ω : Set Point)] f := (test_memLp φ).coeFn_toLp
    exact hφ.trans (restrictL2_averageGlobalL2_ae hρ hρc hK hu).symm
  have hgrad (i : Fin 2) : H1.gradient Ω W i = restrictL2 hΩ (averageGlobalL2 ρ (g i)) := by
    apply Lp.ext
    have he : (H1.gradient Ω W i : Point → ℂ) =ᵐ[volume.restrict (Ω : Set Point)]
        fun x => fderiv ℝ f x (EuclideanSpace.single i 1) := (testPartial_memLp φ i).coeFn_toLp
    have he' := he.trans (Eventually.of_forall fun x => fderiv_smoothConvolution_weakGradient hρ hρc u x i)
    exact he'.trans (restrictL2_averageGlobalL2_ae hρ hρc hK (hg i)).symm
  have hvalNorm : ‖H1.value Ω (W - U)‖ ≤ ε / 4 := by
    rw [map_sub, hval, show H1.value Ω U = restrictL2 hΩ v from value_restrictH1 hΩ u, ← map_sub]
    exact (norm_restrictL2_le hΩ _).trans hAV
  have hgradNorm (i : Fin 2) : ‖H1.gradient Ω (W - U) i‖ ≤ ε / 4 := by
    rw [map_sub, PiLp.sub_apply, hgrad, show H1.gradient Ω U i = restrictL2 hΩ (g i) from gradient_restrictH1 hΩ u i,
      ← map_sub]
    exact (norm_restrictL2_le hΩ _).trans (hAG i)
  have hsq : ‖W - U‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_sobolev, Fin.sum_univ_two]
    have hv₂ := pow_le_pow_left₀ (norm_nonneg _) hvalNorm 2
    have hg₀ := pow_le_pow_left₀ (norm_nonneg _) (hgradNorm 0) 2
    have hg₁ := pow_le_pow_left₀ (norm_nonneg _) (hgradNorm 1) 2
    nlinarith only [hv₂, hg₀, hg₁, sq_pos_of_pos hε]
  refine ⟨W, Submodule.subset_span (mem_range_self φ), ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq

end PlanarEigenvalueComparison
