module

public import PlanarEigenvalueComparison.GlobalTranslations
public import PlanarEigenvalueComparison.Restriction

/-! # Compact support of a global Sobolev function and its gradient -/

@[expose] public noncomputable section

open Filter MeasureTheory Set TopologicalSpace

namespace PlanarEigenvalueComparison

/-- A global `L²` function vanishes almost everywhere outside `K`. -/
def VanishesOutside (K : Set Point) (u : L2 WholePlane) : Prop := ∀ᵐ x ∂volume, x ∉ K → u x = 0

theorem VanishesOutside.integrable {K : Set Point} (hK : IsCompact K) {u : L2 WholePlane}
    (hu : VanishesOutside K u) : Integrable (u : Point → ℂ) := by
  have hL : MemLp (u : Point → ℂ) 2 (volume : Measure Point) :=
    (congrArg (fun μ : Measure Point => MemLp (u : Point → ℂ) 2 μ) wholePlaneMeasure_eq_volume).mp (Lp.memLp u)
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.isBounded.measure_lt_top.ne
  have huK : Integrable (u : Point → ℂ) (volume.restrict K) := (hL.restrict K).integrable (by norm_num)
  have hI := (integrable_indicator_iff hK.measurableSet).mpr huK
  apply hI.congr
  filter_upwards [hu] with x hx
  by_cases hxK : x ∈ K <;> simp [hxK, hx]

theorem VanishesOutside.gradient {K : Set Point} (hK : IsClosed K) {u : H1 WholePlane}
    (hu : VanishesOutside K (H1.value WholePlane u)) (i : Fin 2) :
    VanishesOutside K (H1.gradient WholePlane u i) := by
  let U : Opens Point := ⟨Kᶜ, hK.isOpen_compl⟩
  let hU : U ≤ WholePlane := le_top
  let v := restrictH1 hU u
  have ha : ∀ᵐ x ∂volume.restrict (U : Set Point), H1.value WholePlane u x = 0 :=
    (ae_restrict_iff' U.isOpen.measurableSet).mpr hu
  have hv : v = 0 := by
    apply H1.value_injective U
    rw [value_restrictH1, map_zero]
    apply Lp.ext
    filter_upwards [restrictL2_ae hU (H1.value WholePlane u), ha, Lp.coeFn_zero ℂ 2 (volume.restrict (U : Set Point))]
      with x hx hu₀ hzero
    exact hx.trans (hu₀.trans hzero.symm)
  have hg := gradient_restrictH1 hU u i
  rw [show restrictH1 hU u = 0 from hv, map_zero, PiLp.zero_apply] at hg
  apply (ae_restrict_iff' U.isOpen.measurableSet).mp
  filter_upwards [restrictL2_ae hU (H1.gradient WholePlane u i), Lp.coeFn_zero ℂ 2 (volume.restrict (U : Set Point))]
    with x hx hz
  rw [← hx, ← hg, hz]
  rfl

end PlanarEigenvalueComparison
