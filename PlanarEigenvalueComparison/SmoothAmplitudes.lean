module

public import PlanarEigenvalueComparison.FourierAmplitude
public import PlanarEigenvalueComparison.NegativeFamilies
public import PlanarEigenvalueComparison.DenseTests

/-! # Smooth negative amplitudes for the Fourier–resolvent kernel -/

@[expose] public noncomputable section

open Set TopologicalSpace
open scoped Distributions InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

theorem continuous_fourierAmplitudeForm_diag (hb : Bornology.IsBounded (Ω : Set Point)) (s : ℝ) :
    Continuous (fun a : L2 (lowFrequencies s) => (fourierAmplitudeForm hb s a a).re) := by
  let T := (weightedFourierRestriction hb s).adjoint
  let R := dirichletResolventOnValues Ω s
  have h₁ : Continuous (fun a : L2 (lowFrequencies s) => ⟪a, a⟫_ℂ) := continuous_id.inner continuous_id
  have h₂ : Continuous (fun a : L2 (lowFrequencies s) => ⟪T a, R (T a)⟫_ℂ) :=
    T.continuous.inner (R.continuous.comp T.continuous)
  simp_rw [fourierAmplitudeForm_diag]
  exact Complex.continuous_re.comp (h₁.add h₂)

/-- The negative amplitudes can be chosen smooth with compact support in
the low-frequency ball. -/
theorem exists_negativeFourierSmoothFamily (hb : Bornology.IsBounded (Ω : Set Point))
    (hLip : HasLipschitzBoundary (Ω : Set Point)) {s : ℝ} (hregular : dirichletEigenspace Ω s = ⊥) :
    ∃ φ : Fin (Module.finrank ℂ (eigenvalueSubspaceLT (H10 Ω) s)) → 𝓓(lowFrequencies s, ℂ),
      NegativeFamily (fourierAmplitudeForm hb s) (fun i => testValueLinear (lowFrequencies s) (φ i)) := by
  classical
  obtain ⟨E, hfin, hneg, hr⟩ := exists_negativeFourierAmplitudeSpace hb hLip hregular
  let _ := hfin
  let b := Module.finBasis ℂ E
  have hFam := hneg.negativeFamily_of_basis b
  have hcont := continuous_fourierAmplitudeForm_diag hb s
  let T := testValueLinear (lowFrequencies s)
  obtain ⟨v, hv, hnegv⟩ := exists_negativeFamily_of_dense _ hcont (denseRange_testValueLinear _) hFam
  choose φ hφ using hv
  have he : v = fun i => T (φ i) := funext fun i => (hφ i).symm
  rw [he] at hnegv
  exact hr ▸ ⟨φ, hnegv⟩

end PlanarEigenvalueComparison
