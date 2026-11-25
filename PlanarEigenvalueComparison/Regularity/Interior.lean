/- Adapted from the FourthRatio project, commit 55ff1f42612a01b2fbe4a1eafc618cdcf83c3b75 (Apache-2.0). -/
module

public import PlanarEigenvalueComparison.Regularity.HelmholtzLift

/-! # Interior analyticity for a distributional Helmholtz solution -/

@[expose] public noncomputable section

open MeasureTheory Metric Filter Topology Function Set

namespace FourthRatio

variable {N : ℕ}

theorem analytic_rep_of_weak_helmholtz {D : Set (RN N)} (hDo : IsOpen D) {u : RN N → ℝ}
    (hu : LocallyIntegrable u) {s : ℝ} (hs : 0 ≤ s)
    (hweak : ∀ φ : RN N → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ x, u x * Laplacian.laplacian φ x) = -s * ∫ x, u x * φ x) :
    ∃ f : RN N → ℝ, AnalyticOnNhd ℝ f D ∧ u =ᵐ[volume.restrict D] f := by
  have hW := weakHarmonic_lift hu hs hweak
  let c := Real.sqrt s
  have hV : IsOpen (xpartL N ⁻¹' D) := hDo.preimage (xpartL N).continuous
  obtain ⟨g, hga, hgae⟩ := weakHarmonic_analytic (n := N + 1) (by omega) hV hW
  have h1 := measurePreserving_joinEq.quasiMeasurePreserving.ae hgae
  have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (RN N)))).quasiMeasurePreserving.ae h1
  have h3 := Measure.ae_ae_of_ae_prod h2
  obtain ⟨t, ht⟩ := h3.exists
  let f : RN N → ℝ := fun x => g (joinEq N (x, t)) / Real.cosh (c * t)
  have hcosh : 0 < Real.cosh (c * t) := Real.cosh_pos _
  have hfa : AnalyticOnNhd ℝ f D := by
    intro x hx
    have hmem : joinL N x + t • eLast N ∈ xpartL N ⁻¹' D := by
      rw [← joinEq_eq]
      simpa [xpartL_joinEq] using hx
    have haff : AnalyticAt ℝ (fun y => joinL N y + t • eLast N) x :=
      (joinL N).analyticAt x |>.add analyticAt_const
    have hcomp : AnalyticAt ℝ (g ∘ fun y => joinL N y + t • eLast N) x :=
      AnalyticAt.comp (f := fun y => joinL N y + t • eLast N) (hga _ hmem) haff
    have he : f = fun y => (g ∘ fun y => joinL N y + t • eLast N) y * (Real.cosh (c * t))⁻¹ := by
      funext y
      simp [f, joinEq_eq, div_eq_mul_inv]
    rw [he]
    exact hcomp.mul analyticAt_const
  refine ⟨f, hfa, ?_⟩
  rw [EventuallyEq, ae_restrict_iff' hDo.measurableSet]
  filter_upwards [ht] with x hx hxD
  have hmem : joinEq N (x, t) ∈ xpartL N ⁻¹' D := by simpa [xpartL_joinEq] using hxD
  have he := hx hmem
  simp only [Prod.swap, liftFun_joinEq] at he
  change u x = g (joinEq N (x, t)) / Real.cosh (c * t)
  rw [eq_div_iff hcosh.ne']
  exact he

end FourthRatio
