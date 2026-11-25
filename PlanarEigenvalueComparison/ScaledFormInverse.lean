module

public import PlanarEigenvalueComparison.Resolvent
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Ring

/-! # Analytic scaled inverses for form-domain forcing terms -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 6

open Filter
open scoped InnerProductSpace Topology

namespace PlanarEigenvalueComparison

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The reduced inverse applied after projecting the forcing term. -/
def regularShiftedInverse (j : V →L[ℂ] H) (c z : ℂ) : V →L[ℂ] V :=
  let E := reducedFormDomain j c
  E.subtypeL.comp ((Ring.inverse (shiftedGram (reducedInclusion j c) z)).comp E.orthogonalProjectionOnto)

/-- The inverse with the simple pole removed by multiplication by `z - c`. -/
def scaledShiftedInverse (j : V →L[ℂ] H) (c z : ℂ) : V →L[ℂ] V :=
  (-c) • (resonantEigenspace j c).starProjection + (z - c) • regularShiftedInverse j c z

theorem regularShiftedInverse_analyticAt (j : V →L[ℂ] H) {c z : ℂ}
    (h : IsUnit (shiftedGram (reducedInclusion j c) z)) : AnalyticAt ℂ (regularShiftedInverse j c) z := by
  let E := reducedFormDomain j c
  let jE := reducedInclusion j c
  let P : V →L[ℂ] E := E.orthogonalProjectionOnto
  let post := (ContinuousLinearMap.compL ℂ V E V) E.subtypeL
  let pre := (ContinuousLinearMap.compL ℂ V E E).flip P
  have hshift : AnalyticAt ℂ (shiftedGram jE) z := analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
  have hinv := analyticOnNhd_inverse (𝕜 := ℂ) (shiftedGram jE z) h
  exact ((post.comp pre).analyticAt _).comp (hinv.comp hshift)

theorem scaledShiftedInverse_analyticAt (j : V →L[ℂ] H) {c z : ℂ}
    (h : IsUnit (shiftedGram (reducedInclusion j c) z)) : AnalyticAt ℂ (scaledShiftedInverse j c) z :=
  analyticAt_const.add ((analyticAt_id.sub analyticAt_const).smul (regularShiftedInverse_analyticAt j h))

theorem scaledShiftedInverse_at_resonance (j : V →L[ℂ] H) (c : ℂ) (v : V) :
    scaledShiftedInverse j c c v = (-c) • (resonantEigenspace j c).starProjection v := by
  simp [scaledShiftedInverse]

set_option maxHeartbeats 1050000 in
theorem shiftedGram_scaledShiftedInverse (j : V →L[ℂ] H) {c z : ℂ} (hc : c ≠ 0)
    (hz : IsUnit (shiftedGram (reducedInclusion j c) z)) (v : V) :
    shiftedGram j z (scaledShiftedInverse j c z v) = (z - c) • v := by
  let D := resonantEigenspace j c
  let E := reducedFormDomain j c
  let p := D.starProjection v
  let q := E.orthogonalProjectionOnto v
  let T := shiftedGram (reducedInclusion j c) z
  have hp : gramOperator j p = c⁻¹ • p :=
    Module.End.mem_eigenspace_iff.mp (D.orthogonalProjectionOnto v).property
  have hP : shiftedGram j z p = (1 - z * c⁻¹) • p := by
    change p - z • gramOperator j p = _
    rw [hp, smul_smul, sub_smul, one_smul]
  have hQ : shiftedGram j z (regularShiftedInverse j c z v) = (q : V) := by
    change shiftedGram j z ((Ring.inverse T q : E) : V) = (q : V)
    rw [← shiftedGram_reduced_apply j c]
    exact congrArg Subtype.val (DFunLike.congr_fun (Ring.mul_inverse_cancel T hz) q)
  have hcoef : -c * (1 - z * c⁻¹) = z - c := by
    have h : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
    calc
      _ = -c + z * (c * c⁻¹) := by ring
      _ = _ := by rw [h, mul_one]; ring
  change shiftedGram j z ((-c) • p + (z - c) • regularShiftedInverse j c z v) = _
  rw [map_add, map_smul, map_smul, hP, hQ, smul_smul, hcoef, ← smul_add]
  exact congrArg (fun w : V => (z - c) • w) (D.starProjection_add_starProjection_orthogonal v)

theorem eventually_isUnit_reducedShiftedGram {j : V →L[ℂ] H} (hj : IsCompactOperator j)
    {c : ℂ} (hc : c ≠ 0) : ∀ᶠ z in 𝓝 c, IsUnit (shiftedGram (reducedInclusion j c) z) := by
  have hcont : Continuous (shiftedGram (reducedInclusion j c)) := continuous_const.sub
    (continuous_id.smul continuous_const)
  exact (Units.isOpen.preimage hcont).mem_nhds (isUnit_reducedShiftedGram hj hc)

end PlanarEigenvalueComparison
