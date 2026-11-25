module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-! # The negative-amplitude calculation for the Fourier–resolvent kernel -/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- If the augmented operator `G = A + S S†` is invertible and nonnegative,
then the trial map `S† G⁻¹ A` carries each negative direction for `A` to a
negative direction for the amplitude form `1 + S† A⁻¹ S`. -/
theorem exists_negativeAmplitudeMap (A G : (V →L[ℂ] V)ˣ) (S : W →L[ℂ] V)
    (hG : (G : V →L[ℂ] V) = (A : V →L[ℂ] V) + S.comp S.adjoint)
    (hGsymm : (G : V →L[ℂ] V).IsSymmetric)
    (hGnonneg : ∀ z : V, 0 ≤ (⟪z, (G : V →L[ℂ] V) z⟫_ℂ).re) :
    ∃ F : V →L[ℂ] W, ∀ u : V, (⟪(A : V →L[ℂ] V) u, u⟫_ℂ).re < 0 →
      (⟪F u, F u⟫_ℂ + ⟪S (F u), (↑A⁻¹ : V →L[ℂ] V) (S (F u))⟫_ℂ).re < 0 := by
  let av := (A : V →L[ℂ] V)
  let ai := (↑A⁻¹ : V →L[ℂ] V)
  let gv := (G : V →L[ℂ] V)
  let gi := (↑G⁻¹ : V →L[ℂ] V)
  let F := S.adjoint.comp (gi.comp av)
  refine ⟨F, fun u hu => ?_⟩
  let z := gi (av u)
  let a := F u
  have haz : a = S.adjoint z := rfl
  have hAI (x : V) : av (ai x) = x := DFunLike.congr_fun (Units.mul_inv A) x
  have hIA (x : V) : ai (av x) = x := DFunLike.congr_fun (Units.inv_mul A) x
  have hGz : gv z = av u := DFunLike.congr_fun (Units.mul_inv G) (av u)
  have hGapply (x : V) : gv x = av x + S (S.adjoint x) := DFunLike.congr_fun hG x
  have hz : z + ai (S a) = u := by
    apply (Function.LeftInverse.injective hIA)
    rw [map_add, hAI, haz, ← hGapply, hGz]
  have htrial : a + S.adjoint (ai (S a)) = S.adjoint u := by
    calc
      _ = S.adjoint (z + ai (S a)) := by rw [map_add, haz]
      _ = _ := congrArg S.adjoint hz
  have hpair : ⟪a, a⟫_ℂ + ⟪S a, ai (S a)⟫_ℂ = ⟪av u, u⟫_ℂ - ⟪z, gv z⟫_ℂ := by
    calc
      _ = ⟪a, a + S.adjoint (ai (S a))⟫_ℂ := by rw [inner_add_right, S.adjoint_inner_right]
      _ = ⟪a, S.adjoint u⟫_ℂ := congrArg (fun w => ⟪a, w⟫_ℂ) htrial
      _ = ⟪z, S (S.adjoint u)⟫_ℂ := by rw [haz, S.adjoint_inner_left]
      _ = ⟪z, gv u - av u⟫_ℂ := by rw [hGapply, add_sub_cancel_left]
      _ = ⟪av u, u⟫_ℂ - ⟪z, gv z⟫_ℂ := by
        have hsymm : ⟪gv z, u⟫_ℂ = ⟪z, gv u⟫_ℂ := hGsymm z u
        rw [inner_sub_right, ← hsymm, hGz]
  change (⟪a, a⟫_ℂ + ⟪S a, ai (S a)⟫_ℂ).re < 0
  rw [hpair, Complex.sub_re]
  exact sub_neg.mpr (hu.trans_le (hGnonneg z))

end PlanarEigenvalueComparison
