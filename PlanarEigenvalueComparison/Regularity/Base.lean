/- Adapted from the FourthRatio project, commit 55ff1f42612a01b2fbe4a1eafc618cdcf83c3b75 (Apache-2.0). -/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cutoffs and Laplacian identities used in Weyl's lemma -/

@[expose] public noncomputable section

open MeasureTheory Metric Filter Topology Function Set
open scoped Manifold RealInnerProductSpace

namespace FourthRatio

open InnerProductSpace

abbrev RN (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {N : ℕ}

lemma exists_cutoff {K E : Set (RN N)} (hK : IsCompact K) (hE : IsOpen E) (hKE : K ⊆ E) :
    ∃ χ : RN N → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ E ∧ ∃ U, IsOpen U ∧ K ⊆ U ∧ ∀ x ∈ U, χ x = 1 := by
  obtain ⟨V, hVo, hKV, hVE, hVc⟩ := exists_open_between_and_isCompact_closure hK hE hKE
  have hKi : K ⊆ interior (closure V) :=
    hKV.trans (interior_maximal subset_closure hVo)
  obtain ⟨g, hg1, hg0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, RN N) (n := (⊤ : ℕ∞)) hK.isClosed hKi
  have hsupp : tsupport g ⊆ closure V := by
    refine closure_minimal (fun x hx => ?_) isClosed_closure
    by_contra h
    exact hx (hg0 x h)
  refine ⟨g, contMDiff_iff_contDiff.mp g.contMDiff, ?_, hsupp.trans hVE, ?_⟩
  · exact hVc.of_isClosed_subset (isClosed_tsupport _) hsupp
  · obtain ⟨U, hU, hKU, hU1⟩ := eventually_nhdsSet_iff_exists.mp hg1
    exact ⟨U, hU, hKU, hU1⟩


/-- Laplacian of a radial function `x ↦ G(|x|²)`. -/
lemma laplacian_radial_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) (G G' G'' : ℝ → ℝ)
    (hG : ∀ s, HasDerivAt G (G' s) s) (hG' : ∀ s, HasDerivAt G' (G'' s) s) (x : E) :
    Laplacian.laplacian (fun z : E => G (‖z‖ ^ 2)) x =
      2 * Fintype.card ι * G' (‖x‖^2) + 4 * ‖x‖^2 * G'' (‖x‖^2) := by
  have hd : ∀ y : E, HasFDerivAt (fun z => G (‖z‖ ^ 2)) (G' (‖y‖^2) • (2 • innerSL ℝ y)) y := by
    intro y
    exact (hG _).comp_hasFDerivAt y (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hf : (fun y => fderiv ℝ (fun z => G (‖z‖ ^ 2)) y) =
      fun y => G' (‖y‖^2) • ((2 • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) y) := by
    funext y; rw [(hd y).fderiv]; simp
  have h1 : HasFDerivAt (fun y : E => G' (‖y‖^2)) (G'' (‖x‖^2) • (2 • innerSL ℝ x)) x :=
    (hG' _).comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := (2 • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt (x := x)
  have h3 : HasFDerivAt (fun y => fderiv ℝ (fun z => G (‖z‖ ^ 2)) y)
      ((G' (‖x‖^2)) • (2 • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) +
        (ContinuousLinearMap.smulRight ((G'' (‖x‖^2)) • (2 • innerSL ℝ x)) (2 • innerSL ℝ x))) x := by
    rw [hf]; convert h1.smul h2 using 1
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ v]
  simp only [iteratedFDeriv_two_apply, h3.fderiv]
  simp [Finset.sum_add_distrib, innerSL_apply_apply]
  have hs : ∑ i, ⟪x, v i⟫ * ⟪x, v i⟫ = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← v.sum_inner_mul_inner x x]
    simp [real_inner_comm]
  have : ∑ i, G'' (‖x‖ ^ 2) * (2 * ⟪x, v i⟫) * (2 * ⟪x, v i⟫) =
      4 * G'' (‖x‖ ^ 2) * ∑ i, ⟪x, v i⟫ * ⟪x, v i⟫ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [this, hs]
  have hdiag (i : ι) : (innerSL ℝ (v i)) (v i) = 1 := v.inner_eq_one i
  simp [hdiag] <;> ring


/-! ### Integration by parts -/

/-- `⟨∇Ψ, ∇φ⟩` in coordinates. -/
lemma inner_gradient_eq_sum (Ψ φ : RN N → ℝ) (x : RN N) :
    ⟪gradient Ψ x, gradient φ x⟫ =
      ∑ i, fderiv ℝ Ψ x (EuclideanSpace.basisFun (Fin N) ℝ i) *
        fderiv ℝ φ x (EuclideanSpace.basisFun (Fin N) ℝ i) := by
  rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_inner_mul_inner (gradient Ψ x) (gradient φ x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (gradient φ x), gradient, gradient,
    InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]

/-- The Laplacian in coordinates. -/
lemma laplacian_eq_sum {Ψ : RN N → ℝ} (hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ)
    (x : RN N) :
    Laplacian.laplacian Ψ x = ∑ i, fderiv ℝ (fun z => fderiv ℝ Ψ z
      (EuclideanSpace.basisFun (Fin N) ℝ i)) x (EuclideanSpace.basisFun (Fin N) ℝ i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin N) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ Ψ) x :=
    ((hΨ.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiable (by simp)) x
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- **Integration by parts** `∫ ⟨∇Ψ, ∇φ⟩ = -∫ ΔΨ φ` for smooth `Ψ` and a test function `φ`. -/
lemma integral_inner_gradient_eq_neg_laplacian {Ψ φ : RN N → ℝ}
    (hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, ⟪gradient Ψ x, gradient φ x⟫ = - ∫ x, Laplacian.laplacian Ψ x * φ x := by
  set b := EuclideanSpace.basisFun (Fin N) ℝ
  simp_rw [inner_gradient_eq_sum, laplacian_eq_sum hΨ, Finset.sum_mul]
  have hΨ1 : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => fderiv ℝ Ψ z (b i)) := fun i =>
    (hΨ.fderiv_right (m := (⊤ : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiff_const
  have hc1 : ∀ i, Continuous (fun x => fderiv ℝ Ψ x (b i) * fderiv ℝ φ x (b i)) := fun i =>
    (hΨ1 i).continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hc2 : ∀ i, Continuous (fun x => fderiv ℝ (fun z => fderiv ℝ Ψ z (b i)) x (b i) * φ x) :=
    fun i => (((hΨ1 i).continuous_fderiv (by simp)).clm_apply continuous_const).mul hφ.continuous
  rw [integral_finsetSum _ (fun i _ => (hc1 i).integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) (b i)).mul_left),
    integral_finsetSum _ (fun i _ => (hc2 i).integrable_of_hasCompactSupport hφc.mul_left),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hc2 i).integrable_of_hasCompactSupport hφc.mul_left)
    ((hc1 i).integrable_of_hasCompactSupport (hφc.fderiv_apply (𝕜 := ℝ) (b i)).mul_left)
    (((hΨ1 i).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    (fun x _ => (hΨ1 i).differentiable (by simp) x)
    (fun x _ => hφ.differentiable (by simp) x)

lemma gradient_eq_zero_of_notMem_tsupport {φ : RN N → ℝ} {x : RN N} (hx : x ∉ tsupport φ) :
    gradient φ x = 0 := by
  have : fderiv ℝ φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_fderiv_subset ℝ h))
  simp [gradient, this]


/-! ### The Laplacian of a test function -/

lemma contDiff_laplacian {ψ : RN N → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Laplacian.laplacian ψ) := by
  have : Laplacian.laplacian ψ = fun x => ∑ i, fderiv ℝ (fun z => fderiv ℝ ψ z
      (EuclideanSpace.basisFun (Fin N) ℝ i)) x (EuclideanSpace.basisFun (Fin N) ℝ i) :=
    funext (laplacian_eq_sum hψ)
  rw [this]
  refine ContDiff.sum fun i _ => ?_
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z => fderiv ℝ ψ z (EuclideanSpace.basisFun (Fin N) ℝ i)) :=
    (hψ.fderiv_right (m := (⊤ : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiff_const
  exact (h1.fderiv_right (m := (⊤ : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).clm_apply
    contDiff_const

lemma laplacian_eq_zero_of_notMem_tsupport {ψ : RN N → ℝ} {x : RN N} (hx : x ∉ tsupport ψ) :
    Laplacian.laplacian ψ x = 0 := by
  have h : ψ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    have := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hx
    filter_upwards [this] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  rw [(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin N) ℝ)]
  simp

lemma hasCompactSupport_laplacian {ψ : RN N → ℝ} (hψc : HasCompactSupport ψ) :
    HasCompactSupport (Laplacian.laplacian ψ) :=
  hψc.mono' fun _ hx => by
    by_contra h
    exact hx (laplacian_eq_zero_of_notMem_tsupport h)

/-- Symmetric integration by parts `∫ ΔΨ φ = ∫ Ψ Δφ` for two test functions. -/
lemma integral_laplacian_mul_comm {Ψ φ : RN N → ℝ}
    (hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hΨc : HasCompactSupport Ψ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∫ x, Laplacian.laplacian Ψ x * φ x = ∫ x, Ψ x * Laplacian.laplacian φ x := by
  have h1 := integral_inner_gradient_eq_neg_laplacian hΨ hφ hφc
  have h2 := integral_inner_gradient_eq_neg_laplacian hφ hΨ hΨc
  have h3 : ∫ x, ⟪gradient Ψ x, gradient φ x⟫ = ∫ x, ⟪gradient φ x, gradient Ψ x⟫ := by
    simp_rw [real_inner_comm (gradient Ψ _)]
  have : ∫ x, Laplacian.laplacian φ x * Ψ x = ∫ x, Ψ x * Laplacian.laplacian φ x := by
    simp_rw [mul_comm]
  linarith

end FourthRatio
