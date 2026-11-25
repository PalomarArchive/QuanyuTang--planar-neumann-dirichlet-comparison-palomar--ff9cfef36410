module

public import PlanarEigenvalueComparison.PoleRemoval
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Positivity of the geometric kernel on the frequency disk -/

@[expose] public noncomputable section

open Filter Matrix
open scoped ComplexOrder InnerProductSpace Matrix Topology

namespace PlanarEigenvalueComparison

/-- The factor used in the Fourier–resolvent kernel and in the gluing identity. -/
def geometricKernel (s : ℝ) (K L : Point) : ℂ := ((s - ⟪K, L⟫_ℝ)⁻¹ : ℝ)

theorem abs_inner_lt_of_mem_frequencyDisk {s : ℝ} {K L : Point}
    (hK : K ∈ frequencyDisk s) (hL : L ∈ frequencyDisk s) : |⟪K, L⟫_ℝ| < s := by
  change ‖K‖ ^ 2 < s at hK
  change ‖L‖ ^ 2 < s at hL
  exact (abs_real_inner_le_norm K L).trans_lt (by nlinarith [sq_nonneg (‖K‖ - ‖L‖)])

private theorem plane_gram_posSemidef {ι : Type*} [Finite ι] (K : ι → Point) :
    (Matrix.of fun i j => (⟪K i, K j⟫_ℝ : ℂ)).PosSemidef := by
  let X : Matrix (Fin 2) ι ℂ := Matrix.of fun a i => (K i a : ℂ)
  have heq : (Matrix.of fun i j => (⟪K i, K j⟫_ℝ : ℂ)) = Xᴴ * X := by
    ext i j
    simp [X, Matrix.mul_apply, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self X

private theorem posSemidef_entrywise_pow {ι : Type*} [Finite ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (n : ℕ) : (Matrix.of fun i j => A i j ^ n).PosSemidef := by
  induction n with
  | zero =>
    convert Matrix.posSemidef_vecMulVec_self_star (fun _ : ι => (1 : ℂ)) using 1
    ext i j
    simp [Matrix.vecMulVec, Pi.star_apply]
  | succ n ih =>
    convert ih.hadamard hA using 1
    ext i j
    simp [Matrix.hadamard_apply, pow_succ]

/-- The geometric kernel has positive semidefinite point matrices on its disk. -/
theorem geometricKernel_posSemidef {ι : Type*} [Finite ι] {s : ℝ} (hs : 0 < s) (K : ι → Point)
    (hK : ∀ i, K i ∈ frequencyDisk s) : (Matrix.of fun i j => geometricKernel s (K i) (K j)).PosSemidef := by
  let A : Matrix ι ι ℂ := Matrix.of fun i j => ((⟪K i, K j⟫_ℝ / s : ℝ) : ℂ)
  have hA : A.PosSemidef := by
    have heq : A = s⁻¹ • (Matrix.of fun i j => (⟪K i, K j⟫_ℝ : ℂ)) := by
      ext i j
      simp [A, div_eq_mul_inv, Complex.real_smul, mul_comm]
    rw [heq]
    exact (plane_gram_posSemidef K).smul (inv_nonneg.mpr hs.le)
  let T (n : ℕ) : Matrix ι ι ℂ := s⁻¹ • (Matrix.of fun i j => A i j ^ n)
  have hT (n : ℕ) : (T n).PosSemidef :=
    (posSemidef_entrywise_pow hA n).smul (inv_nonneg.mpr hs.le)
  have hconv : Tendsto (fun n : ℕ => ∑ r ∈ Finset.range n, T r) atTop
      (𝓝 (Matrix.of fun i j => geometricKernel s (K i) (K j))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hinner := abs_inner_lt_of_mem_frequencyDisk (hK i) (hK j)
    have hratio : ‖A i j‖ < 1 := by
      simp only [A, Matrix.of_apply, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hs]
      exact (div_lt_iff₀ hs).mpr (by simpa using hinner)
    have heq : ((s⁻¹ : ℝ) : ℂ) * (1 - A i j)⁻¹ = geometricKernel s (K i) (K j) := by
      have hgap : (s - ⟪K i, K j⟫_ℝ) ≠ 0 :=
        ne_of_gt (sub_pos.mpr ((le_abs_self _).trans_lt hinner))
      simp only [A, Matrix.of_apply, geometricKernel, Complex.ofReal_inv, Complex.ofReal_div,
        Complex.ofReal_sub]
      have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
      have hgc : (s : ℂ) - (⟪K i, K j⟫_ℝ : ℂ) ≠ 0 := by exact_mod_cast hgap
      rw [show (1 : ℂ) - (⟪K i, K j⟫_ℝ : ℂ) / s =
        ((s : ℂ) - (⟪K i, K j⟫_ℝ : ℂ)) / s by field_simp]
      field_simp
    have hsum := ((hasSum_geometric_of_norm_lt_one hratio).mul_left ((s⁻¹ : ℝ) : ℂ))
    rw [heq] at hsum
    simpa [T, Matrix.sum_apply, Complex.real_smul] using hsum.tendsto_sum_nat
  exact Matrix.posSemidef_is_closed.mem_of_tendsto hconv
    (Eventually.of_forall fun n => Matrix.posSemidef_sum (Finset.range n) (fun r _ => hT r))

/-- Multiplication by the geometric kernel preserves positive semidefiniteness
of every finite point matrix. -/
theorem geometricKernel_mul_posSemidef {ι : Type*} [Finite ι] {s : ℝ} (hs : 0 < s) (K : ι → Point)
    (hK : ∀ i, K i ∈ frequencyDisk s) {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) :
    (Matrix.of fun i j => geometricKernel s (K i) (K j) * Q i j).PosSemidef :=
  (geometricKernel_posSemidef hs K hK).hadamard hQ

end PlanarEigenvalueComparison
