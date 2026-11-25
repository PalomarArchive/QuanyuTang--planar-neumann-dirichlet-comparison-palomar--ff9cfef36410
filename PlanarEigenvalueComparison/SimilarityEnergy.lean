module

public import PlanarEigenvalueComparison.SimilarityJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Planar Dirichlet energy under a similarity -/

public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace

namespace PlanarEigenvalueComparison

variable (S : NeumannProduct.Similarity 2) (Ω : Opens Point)

private theorem similarityCoordinate_orthogonal (j k : Fin 2) :
    ∑ i : Fin 2, similarityCoordinate S i j * similarityCoordinate S i k = if j = k then 1 else 0 := by
  let e (j : Fin 2) : Point := EuclideanSpace.single j 1
  have h (i j : Fin 2) : similarityCoordinate S i j = (S.orthogonal.symm (e j)) i := by
    calc
      _ = ⟪e j, S.orthogonal (e i)⟫_ℝ := by simp [similarityCoordinate, e, EuclideanSpace.inner_single_left]
      _ = ⟪S.orthogonal.symm (e j), e i⟫_ℝ := by
        simpa only [S.orthogonal.apply_symm_apply] using (S.orthogonal.inner_map_map (S.orthogonal.symm (e j)) (e i))
      _ = _ := by simp [e, EuclideanSpace.inner_single_right]
  calc
    _ = ∑ i : Fin 2, (S.orthogonal.symm (e j)) i * (S.orthogonal.symm (e k)) i := by
      simp_rw [h]
    _ = ⟪S.orthogonal.symm (e j), S.orthogonal.symm (e k)⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    _ = ⟪e j, e k⟫_ℝ := S.orthogonal.symm.inner_map_map _ _
    _ = _ := by simp [e, EuclideanSpace.inner_single_left, PiLp.single_apply]

set_option maxHeartbeats 3100000 in
/-- Planar Dirichlet energy is invariant under a similarity. -/
theorem energy_similarityPullbackH1 (u v : H1 (S.imageDomain Ω)) :
    energy Ω (similarityPullbackH1 S Ω u) (similarityPullbackH1 S Ω v) = energy (S.imageDomain Ω) u v := by
  let g (j : Fin 2) := H1.gradient (S.imageDomain Ω) u j
  let h (k : Fin 2) := H1.gradient (S.imageDomain Ω) v k
  let a (i j : Fin 2) : ℂ := similarityCoordinate S i j
  let c : ℂ := (S.scale : ℂ)
  let d : ℂ := ((S.scale ^ 2)⁻¹ : ℝ)
  let P := similarityPullbackL2 S Ω
  have hscale : c * c * d = 1 := by
    dsimp [c, d]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← pow_two, mul_inv_cancel₀ (pow_ne_zero _ S.scale_pos.ne'),
      Complex.ofReal_one]
  have hpair (i : Fin 2) :
      ⟪c • ∑ j, a i j • P (g j), c • ∑ k, a i k • P (h k)⟫_ℂ =
        ∑ j : Fin 2, ∑ k : Fin 2, (a i j * a i k) * ⟪g j, h k⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, show (starRingEnd ℂ) c = c from Complex.conj_ofReal _, sum_inner]
    simp only [inner_sum, ← mul_assoc c c, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [inner_smul_left, inner_smul_right, show (starRingEnd ℂ) (a i j) = a i j from Complex.conj_ofReal _, inner_similarityPullbackL2,
      Complex.real_smul]
    change (c * c) * (a i j * (a i k * (d * ⟪g j, h k⟫_ℂ))) = _
    calc
      _ = (c * c * d) * (a i j * a i k * ⟪g j, h k⟫_ℂ) := by ring
      _ = _ := by rw [hscale, one_mul]
  have hrow (j k : Fin 2) : ∑ i : Fin 2, a i j * a i k = if j = k then 1 else 0 := by
    simp only [a, ← Complex.ofReal_mul, ← Complex.ofReal_sum, similarityCoordinate_orthogonal]
    split <;> simp
  rw [energy_apply, PiLp.inner_apply, energy_apply, PiLp.inner_apply]
  have he (i : Fin 2) :
      ⟪H1.gradient Ω (similarityPullbackH1 S Ω u) i, H1.gradient Ω (similarityPullbackH1 S Ω v) i⟫_ℂ =
        ∑ j : Fin 2, ∑ k : Fin 2, (a i j * a i k) * ⟪g j, h k⟫_ℂ := by
    rw [gradient_similarityPullbackH1 S Ω u i, gradient_similarityPullbackH1 S Ω v i]
    exact hpair i
  simp only [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hrow, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single j]
  · simp [g, h]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

end PlanarEigenvalueComparison
