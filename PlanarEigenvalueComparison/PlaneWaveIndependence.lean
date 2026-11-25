module

public import PlanarEigenvalueComparison.PlaneWaves
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Independent plane waves on a frequency circle -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open MeasureTheory Set TopologicalSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

theorem planeWaveH1_ne_zero (hb : Bornology.IsBounded (Ω : Set Point))
    (hne : (Ω : Set Point).Nonempty) (K : Point) : planeWaveH1 hb K ≠ 0 := by
  intro h
  have hm := mass_planeWaveH1_self hb K
  simp only [h, map_zero, LinearMap.zero_apply] at hm
  have hp : 0 < (volume : Measure Point).real (Ω : Set Point) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_ne_zero volume hne) hb.measure_lt_top.ne
  exact (Complex.ofReal_ne_zero.mpr hp.ne') hm.symm

set_option maxHeartbeats 990000 in
/-- Plane waves with different first components are linearly independent
on any nonempty bounded open set. -/
theorem linearIndependent_planeWaveH1_of_coordinate {ι : Type*}
    (hb : Bornology.IsBounded (Ω : Set Point)) (hne : (Ω : Set Point).Nonempty)
    (K : ι → Point) (hK : Function.Injective (fun i => K i 0)) :
    LinearIndependent ℂ (fun i => planeWaveH1 hb (K i)) := by
  let j := (H1.value Ω).toLinearMap
  let A := ((PiLp.proj 2 (fun _ : Fin 2 => L2 Ω) 0).comp (H1.gradient Ω)).toLinearMap
  have hj : LinearMap.ker j = ⊥ := LinearMap.ker_eq_bot.mpr (H1.value_injective Ω)
  let T : Module.End ℂ (H1 Ω) := j.leftInverse.comp A
  let μ (i : ι) : ℂ := Complex.I * (K i 0 : ℂ)
  have hμ : Function.Injective μ := by
    intro i k h
    apply hK
    exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h)
  apply T.eigenvectors_linearIndependent' μ hμ
  intro i
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, planeWaveH1_ne_zero hb hne _⟩
  change j.leftInverse (H1.gradient Ω (planeWaveH1 hb (K i)) 0) = μ i • planeWaveH1 hb (K i)
  rw [gradient_planeWaveH1, map_smul, show H1.value Ω (planeWaveH1 hb (K i)) = j (planeWaveH1 hb (K i)) from rfl,
    LinearMap.leftInverse_apply_of_inj hj]

/-- An infinite sequence on the radius-`√s` circle whose first
coordinates are distinct. -/
def sphereFrequencies (s : ℝ) (n : ℕ) : Point :=
  let x := Real.sqrt s / (n + 1 : ℝ)
  WithLp.toLp 2 ![x, Real.sqrt (s - x ^ 2)]

theorem norm_sq_sphereFrequencies {s : ℝ} (hs : 0 ≤ s) (n : ℕ) : ‖sphereFrequencies s n‖ ^ 2 = s := by
  let x := Real.sqrt s / (n + 1 : ℝ)
  have hx : 0 ≤ x := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hx' : x ≤ Real.sqrt s := div_le_self (Real.sqrt_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hsq : x ^ 2 ≤ s := by
    rw [← Real.sq_sqrt hs]
    exact pow_le_pow_left₀ hx hx' 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change x ^ 2 + Real.sqrt (s - x ^ 2) ^ 2 = s
  rw [Real.sq_sqrt (sub_nonneg.mpr hsq)]
  ring

theorem injective_firstCoordinate_sphereFrequencies {s : ℝ} (hs : 0 < s) :
    Function.Injective (fun n => sphereFrequencies s n 0) := by
  intro m n h
  change Real.sqrt s / (m + 1 : ℝ) = Real.sqrt s / (n + 1 : ℝ) at h
  have h' : (m + 1 : ℝ)⁻¹ = (n + 1 : ℝ)⁻¹ :=
    mul_left_cancel₀ (Real.sqrt_pos.mpr hs).ne' (by simpa only [div_eq_mul_inv] using h)
  have hn := inv_injective h'
  exact_mod_cast (add_right_cancel hn : (m : ℝ) = n)

end PlanarEigenvalueComparison
