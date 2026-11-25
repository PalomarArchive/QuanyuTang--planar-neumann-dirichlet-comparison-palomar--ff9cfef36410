module

public import PlanarEigenvalueComparison.OrderedSpectrum
import NeumannProduct.L2Dimension
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.RingTheory.Finiteness.Basic

/-! # Completeness of the weak eigenspaces -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

/-- Complex `L²` is infinite-dimensional on a nonempty open subset of the plane. -/
theorem not_moduleFinite_L2 {Ω : Opens Point} (hΩ : (Ω : Set Point).Nonempty) :
    ¬ Module.Finite ℂ (L2 Ω) := by
  intro h
  have : Module.Finite ℂ (L2 Ω) := h
  have : Module.Finite ℝ (L2 Ω) := Module.Finite.trans ℂ (L2 Ω)
  let J : NeumannProduct.L2 Ω →L[ℝ] L2 Ω := Complex.ofRealCLM.compLpL 2 (volume.restrict (Ω : Set Point))
  have hJ : Function.Injective J := by
    intro u v huv
    apply Lp.ext
    have heq : J u =ᵐ[volume.restrict (Ω : Set Point)] J v := huv ▸ EventuallyEq.rfl
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL u, Complex.ofRealCLM.coeFn_compLpL v, heq]
      with x hu hv hx
    change J u x = (u x : ℂ) at hu
    change J v x = (v x : ℂ) at hv
    exact Complex.ofReal_injective (hu.symm.trans (hx.trans hv))
  exact NeumannProduct.not_moduleFinite_L2 (n := 2) (by decide) Ω hΩ
    (Module.Finite.of_injective J.toLinearMap hJ)

theorem denseRange_formInclusion {Ω : Opens Point} {V : Submodule ℂ (H1 Ω)} (hV : H10 Ω ≤ V) :
    DenseRange (formInclusion V) := by
  apply (H10.denseRange_value Ω).mono
  rintro _ ⟨u, rfl⟩
  exact ⟨⟨(u : H1 Ω), hV u.property⟩, rfl⟩

theorem not_moduleFinite_formDomain {Ω : Opens Point} {V : Submodule ℂ (H1 Ω)}
    (hΩ : (Ω : Set Point).Nonempty) (hV : H10 Ω ≤ V) : ¬ Module.Finite ℂ V := by
  intro hfin
  have : Module.Finite ℂ V := hfin
  let J := (formInclusion V).toLinearMap
  have hclosed : IsClosed (J.range : Set (L2 Ω)) := J.range.closed_of_finiteDimensional
  have hdense : Dense (J.range : Set (L2 Ω)) := denseRange_formInclusion hV
  have htop : J.range = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro u
    have hu : u ∈ closure (J.range : Set (L2 Ω)) := hdense u
    rwa [hclosed.closure_eq] at hu
  have hJ : Function.Surjective J := LinearMap.range_eq_top.mp htop
  exact not_moduleFinite_L2 hΩ (Module.Finite.of_surjective J hJ)

set_option maxHeartbeats 1200000 in
/-- The weak eigenspaces of a compact Sobolev form inclusion span a dense
subspace of the form domain. -/
theorem dense_iSup_weakEigenspaces {Ω : Opens Point} {V : Submodule ℂ (H1 Ω)} [CompleteSpace V]
    (hc : IsCompactOperator (formInclusion V)) :
    Dense ((⨆ s : ℝ, (eigenspace V s).comap V.subtype : Submodule ℂ V) : Set V) := by
  let j := formInclusion V
  let T := gramOperator j
  have hT : IsCompactOperator T := gramOperator_isCompact hc
  have hsymm : T.IsSymmetric := gramOperator_isSymmetric j
  have hDense : Dense ((⨆ μ : ℂ, Module.End.eigenspace T.toLinearMap μ : Submodule ℂ V) : Set V) := by
    apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
    apply Submodule.topologicalClosure_eq_top_iff.mpr
    exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT hsymm
  apply hDense.mono
  change (⨆ μ : ℂ, Module.End.eigenspace T.toLinearMap μ) ≤
    (⨆ s : ℝ, (eigenspace V s).comap V.subtype)
  apply iSup_le
  intro μ u hu
  have hTu : T u = μ • u := Module.End.mem_eigenspace_iff.mp hu
  by_cases hu₀ : u = 0
  · rw [hu₀]
    exact Submodule.zero_mem _
  have hμ : μ ≠ 0 := by
    intro hz
    apply hu₀
    exact (gramOperator_injective (formInclusion_injective V)) (by simpa [hz] using hTu)
  have hev : Module.End.HasEigenvalue T.toLinearMap μ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨hu, hu₀⟩
  have hμreal : (μ.re : ℂ) = μ :=
    Complex.conj_eq_iff_re.mp (show (starRingEnd ℂ) μ = μ from hsymm.conj_eigenvalue_eq_self hev)
  let s : ℝ := μ.re⁻¹ - 1
  have hsc : (s : ℂ) + 1 = μ⁻¹ := by
    simp only [s, Complex.ofReal_sub, Complex.ofReal_one, sub_add_cancel, Complex.ofReal_inv, hμreal]
  have hshift : shiftedGram j ((s : ℂ) + 1) u = 0 := by
    rw [hsc]
    simp [shiftedGram, show gramOperator j u = μ • u from hTu, smul_smul, inv_mul_cancel₀ hμ]
  have huE : u ∈ (eigenspace V s).comap V.subtype :=
    (mem_eigenspace_iff_shiftedGram_eq_zero s u).mpr hshift
  exact (le_iSup (fun t : ℝ => (eigenspace V t).comap V.subtype) s) huE

set_option maxHeartbeats 1600000 in
/-- The inclusive spectral count is unbounded on a nonempty domain for
each of the two compact Laplacian form domains. -/
theorem exists_spectral_level {Ω : Opens Point} {V : Submodule ℂ (H1 Ω)} [CompleteSpace V]
    (hΩ : (Ω : Set Point).Nonempty) (hV : H10 Ω ≤ V) (hc : IsCompactOperator (formInclusion V))
    (k : ℕ) : ∃ b : ℝ, (k : Cardinal) ≤ Module.rank ℂ (eigenvalueSubspaceLE V b) := by
  classical
  by_contra hlevels
  let S (n : ℕ) := eigenvalueSubspaceLE V (n : ℝ)
  let d (n : ℕ) := Module.finrank ℂ (S n)
  have hdim (n : ℕ) : d n < k := by
    let _ : Module.Finite ℂ (S n) := finite_eigenvalueSubspaceLE hc n
    have hn : Module.rank ℂ (S n) < (k : Cardinal) := lt_of_not_ge fun h => hlevels ⟨n, h⟩
    rw [← Module.finrank_eq_rank] at hn
    exact_mod_cast hn
  have hfinite : (Set.range d).Finite := (Set.finite_lt_nat k).subset (by
    rintro _ ⟨n, rfl⟩
    exact hdim n)
  let m := hfinite.toFinset.max' (hfinite.toFinset_nonempty.mpr ⟨d 0, 0, rfl⟩)
  have hm : m ∈ Set.range d := hfinite.mem_toFinset.mp (Finset.max'_mem _ _)
  obtain ⟨N, hN⟩ := hm
  have hle (n : ℕ) : S n ≤ S N := by
    rcases le_total n N with hn | hn
    · exact eigenvalueSubspaceLE_mono V (by exact_mod_cast hn)
    · have hSN : S N ≤ S n := eigenvalueSubspaceLE_mono V (by exact_mod_cast hn)
      let _ : Module.Finite ℂ (S n) := finite_eigenvalueSubspaceLE hc n
      have hdn : d n ≤ d N := hN.symm ▸ Finset.le_max' _ _ (hfinite.mem_toFinset.mpr ⟨n, rfl⟩)
      exact (Submodule.eq_of_le_of_finrank_le hSN hdn).symm.le
  have hspan : (⨆ s : ℝ, (eigenspace V s).comap V.subtype) ≤ (S N).comap V.subtype := by
    apply iSup_le
    intro s
    obtain ⟨n, hn⟩ := exists_nat_gt s
    exact Submodule.comap_mono ((le_iSup (fun r : Iic (n : ℝ) => eigenspace V r) ⟨s, hn.le⟩).trans (hle n))
  have hDense : Dense ((S N).comap V.subtype : Set V) := (dense_iSup_weakEigenspaces hc).mono hspan
  let _ : Module.Finite ℂ (S N) := finite_eigenvalueSubspaceLE hc N
  have hclosed : IsClosed ((S N).comap V.subtype : Set V) :=
    (S N).closed_of_finiteDimensional.preimage continuous_subtype_val
  have hsub : V ≤ S N := by
    intro u hu
    have h := hDense ⟨u, hu⟩
    rwa [hclosed.closure_eq] at h
  have hfiniteV : Module.Finite ℂ V := Module.Finite.of_injective (Submodule.inclusion hsub)
    (fun u v h => Subtype.ext (congrArg (fun w : S N => (w : H1 Ω)) h))
  exact not_moduleFinite_formDomain hΩ hV hfiniteV

end PlanarEigenvalueComparison
