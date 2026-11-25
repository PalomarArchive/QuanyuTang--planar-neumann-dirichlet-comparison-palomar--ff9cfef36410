module

public import PlanarEigenvalueComparison.SpectralCompleteness
public import PlanarEigenvalueComparison.PlaneWaves
public import PlanarEigenvalueComparison.ZeroExtension
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The ordered Dirichlet and Neumann eigenvalues on a Lipschitz domain -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

theorem dirichletEigenvalue_attained {Ω : Opens Point} (hΩ : IsAdmissible (Ω : Set Point)) {k : ℕ}
    (hk : 1 ≤ k) : dirichletEigenspace Ω (dirichletEigenvalue Ω k) ≠ ⊥ ∧
      (k : Cardinal) ≤ Module.rank ℂ (eigenvalueSubspaceLE (H10 Ω) (dirichletEigenvalue Ω k)) := by
  have hc : IsCompactOperator (formInclusion (H10 Ω)) := H10.isCompactOperator_value Ω hΩ.2.2.1 hΩ.2.2.2
  exact orderedEigenvalue_attained hc hk (exists_spectral_level hΩ.2.1.nonempty le_rfl hc k)

theorem neumannEigenvalue_attained {Ω : Opens Point} (hΩ : IsAdmissible (Ω : Set Point)) {k : ℕ}
    (hk : 1 ≤ k) : neumannEigenspace Ω (neumannEigenvalue Ω k) ≠ ⊥ ∧
      (k : Cardinal) ≤ Module.rank ℂ
        (eigenvalueSubspaceLE (⊤ : Submodule ℂ (H1 Ω)) (neumannEigenvalue Ω k)) := by
  let _ : CompleteSpace (⊤ : Submodule ℂ (H1 Ω)) :=
    (isClosed_univ : IsClosed (Set.univ : Set (H1 Ω))).isComplete.completeSpace_coe
  have hc := formInclusion_isCompact (⊤ : Submodule ℂ (H1 Ω)) hΩ.2.2.1 hΩ.2.2.2
  exact orderedEigenvalue_attained hc hk (exists_spectral_level hΩ.2.1.nonempty le_top hc k)

theorem neumannEigenvalue_one_eq_zero {Ω : Opens Point} (hΩ : IsAdmissible (Ω : Set Point)) :
    neumannEigenvalue Ω 1 = 0 := by
  let u := planeWaveH1 (Ω := Ω) hΩ.2.2.1 0
  have hg : H1.gradient Ω u = 0 := by
    apply PiLp.ext
    intro i
    simpa [u] using gradient_planeWaveH1 hΩ.2.2.1 (0 : Point) i
  have hu : u ∈ neumannEigenspace Ω 0 := by
    apply mem_eigenspace_iff.mpr
    refine ⟨Submodule.mem_top, fun v _ => ?_⟩
    simp [energy_apply, hg]
  have hu₀ : u ≠ 0 := by
    have hmass : (volume : Measure Point).real (Ω : Set Point) ≠ 0 :=
      (ENNReal.toReal_pos (Ω.isOpen.measure_ne_zero volume hΩ.2.1.nonempty) hΩ.2.2.1.measure_lt_top.ne).ne'
    intro hz
    have heq : mass Ω u u = (((volume : Measure Point).real (Ω : Set Point)) : ℂ) :=
      mass_planeWaveH1_self hΩ.2.2.1 0
    exact hmass (Complex.ofReal_eq_zero.mp (by simpa [hz] using heq.symm))
  let V : Submodule ℂ (H1 Ω) := ⊤
  have hmem : u ∈ eigenvalueSubspaceLE V 0 :=
    (le_iSup (fun r : Iic (0 : ℝ) => eigenspace V r) ⟨0, le_rfl⟩) hu
  have hrank : 0 < Module.rank ℂ (eigenvalueSubspaceLE V 0) :=
    rank_pos_iff_exists_ne_zero.mpr ⟨⟨u, hmem⟩,
      fun h => hu₀ (congrArg (fun v : eigenvalueSubspaceLE V 0 => (v : H1 Ω)) h)⟩
  have hle : neumannEigenvalue Ω 1 ≤ 0 := orderedEigenvalue_le_of_rank (V := V) le_rfl
    (by simpa only [Nat.cast_one] using (Cardinal.one_le_iff_ne_zero.mpr hrank.ne'))
  by_contra hne
  have hlt := lt_of_le_of_ne hle hne
  exact (neumannEigenvalue_attained hΩ (k := 1) le_rfl).1 (eigenspace_eq_bot_of_neg ⊤ hlt)

private theorem H10.eq_zero_of_gradient_eq_zero {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point))
    (u : H10 Ω) (hu : H1.gradient Ω (u : H1 Ω) = 0) : u = 0 := by
  let M : Opens Point := ⊤
  have hΩM : Ω ≤ M := le_top
  let U := extendH10 hΩM u
  have hg : H1.gradient M (U : H1 M) = 0 := by
    apply PiLp.ext
    intro i
    change H1.gradient M (U : H1 M) i = 0
    rw [gradient_extendH10 hΩM u i, hu]
    exact map_zero (extendL2 hΩM)
  obtain ⟨c, hc⟩ := H1.ae_eq_const_of_gradient_eq_zero (Ω := M)
    (by simpa [M] using (isConnected_univ : IsConnected (univ : Set Point))) (U : H1 M) hg
  let v := extendL2 hΩM (H10.value Ω u)
  have hval := extendL2_ae hΩM (H10.value Ω u)
  have hU : H10.value M U = v := value_extendH10 hΩM u
  have hfull : ∀ᵐ x ∂(volume : Measure Point), v x = c := by
    have hce : ∀ᵐ x ∂volume.restrict (M : Set Point), v x = c := hU ▸ hc
    simpa [M] using hce
  let E := (closure (Ω : Set Point))ᶜ
  have hE : IsOpen E := isClosed_closure.isOpen_compl
  have hEn : E.Nonempty := by
    apply Set.nonempty_compl.mpr
    intro heq
    have hbounded := hb.isCompact_closure.isBounded
    rw [heq] at hbounded
    exact NormedSpace.unbounded_univ ℝ Point hbounded
  let _ : (ae ((volume : Measure Point).restrict E)).NeBot :=
    ae_restrict_neBot.mpr (hE.measure_ne_zero _ hEn)
  have hindicator : (v : Point → ℂ) =ᵐ[(volume : Measure Point)]
      (Ω : Set Point).indicator (H10.value Ω u : Point → ℂ) := by
    simpa [M, v] using hval
  have hc₀ : c = 0 := by
    have hzero : ∀ᵐ x ∂(volume : Measure Point).restrict E, v x = 0 := by
      filter_upwards [ae_restrict_of_ae hindicator, ae_restrict_mem hE.measurableSet] with x hx he
      rw [hx, indicator_of_notMem (fun hm => he (subset_closure hm))]
    obtain ⟨x, hx, hy⟩ := ((ae_restrict_of_ae hfull).and hzero).exists
    exact hx.symm.trans hy
  have hext : v = 0 := by
    apply Lp.ext
    have hcu : ∀ᵐ x ∂volume.restrict (M : Set Point), v x = c := by
      simpa [M] using hfull
    filter_upwards [hcu, Lp.coeFn_zero ℂ 2 (volume.restrict (M : Set Point))] with x hx hy
    rw [hx, hy, hc₀]
    rfl
  have huv : H10.value Ω u = 0 := (extendL2 hΩM).injective (by simpa using hext)
  exact Subtype.ext ((H1.value_injective Ω) (by simpa [H10.value] using huv))

theorem dirichletEigenspace_zero_eq_bot {Ω : Opens Point} (hb : Bornology.IsBounded (Ω : Set Point)) :
    dirichletEigenspace Ω 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  obtain ⟨huD, hweak⟩ := mem_eigenspace_iff.mp hu
  have he : ⟪H1.gradient Ω u, H1.gradient Ω u⟫_ℂ = 0 := by simpa using hweak u huD
  have hg : H1.gradient Ω u = 0 := inner_self_eq_zero.mp he
  exact congrArg (fun v : H10 Ω => (v : H1 Ω)) (H10.eq_zero_of_gradient_eq_zero hb ⟨u, huD⟩ hg)

theorem dirichletEigenvalue_pos {Ω : Opens Point} (hΩ : IsAdmissible (Ω : Set Point)) {k : ℕ} (hk : 1 ≤ k) :
    0 < dirichletEigenvalue Ω k := by
  have h := (dirichletEigenvalue_attained hΩ hk).1
  by_contra! hn
  rcases lt_or_eq_of_le hn with hlt | heq
  · exact h (eigenspace_eq_bot_of_neg (H10 Ω) hlt)
  · rw [heq] at h
    exact h (dirichletEigenspace_zero_eq_bot hΩ.2.2.1)

end PlanarEigenvalueComparison
