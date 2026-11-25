module

public import PlanarEigenvalueComparison.ConjugateResidue
public import PlanarEigenvalueComparison.SmoothWaveTraces
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # The residue identity and local cancellation on the strict-gap region -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Filter Set TopologicalSpace
open scoped InnerProductSpace Matrix Topology Classical

namespace PlanarEigenvalueComparison

variable {Ω M : Opens Point} [Fintype (exteriorComponents (Ω : Set Point))]
variable (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point)) (outer : exteriorComponents (Ω : Set Point))
variable (hΩM : Ω ≤ M) (hb : Bornology.IsBounded (M : Set Point))
variable (hinside : exterior (outer : Set Point) ⊆ (M : Set Point))
variable (hCb : ∀ C : exteriorComponents (Ω : Set Point), C ≠ outer → Bornology.IsBounded (C : Set Point))

include hΩM hb hinside hCb in
theorem diagonal_conjugate_energy_of_trace {k : ℝ} {u g : H1 Ω} (K : Point)
    (hpair : FirstOrderPair k u g) (c : exteriorComponents (Ω : Set Point) → ℂ)
    (htr : u - componentWaveLiftH1 χ outer c K hΩ.2.2.1 ∈ H10 Ω) :
    helmholtzForm Ω (k ^ 2) (combinedConjugate k K u g) (combinedConjugate k K u g) =
      ((‖K‖ ^ 2 - k ^ 2 : ℝ) : ℂ) * helmholtzForm Ω (k ^ 2) u u := by
  have ht := HasPlaneWaveTangentialTrace.congr htr (componentWaveLiftH1_tangentialTrace hΩ χ outer c K)
  have hw (i : Fin 2) : boundaryCoordinateForm Ω i u u = 0 := by
    rw [boundaryCoordinateForm_componentWaveLift χ outer hb hΩ hΩM hinside hCb c c K K i htr htr,
      sub_self, mul_zero, zero_mul]
  have h := polarized_conjugate_energy K K 0 hpair hpair ht ht (by simp [hw]) (by simp [hw])
  simpa only [real_inner_self_eq_norm_sq, mul_zero, add_zero] using h

private theorem mass_self_eq_norm_sq_value (a : H1 Ω) : mass Ω a a = ((‖H1.value Ω a‖ ^ 2 : ℝ) : ℂ) := by
  rw [mass_apply]
  exact (inner_self_eq_norm_sq_to_K (H1.value Ω a)).trans (Complex.ofReal_pow _ _).symm

private theorem norm_sq_of_dirichletEigenspace {s : ℝ} (a : H1 Ω) (ha : a ∈ dirichletEigenspace Ω s) :
    ‖a‖ ^ 2 = (s + 1) * ‖H1.value Ω a‖ ^ 2 := by
  have h := inner_of_dirichletEigenspace s (⟨a, ha⟩ : dirichletEigenspace Ω s) ⟨a, ha⟩
  change ⟪a, a⟫_ℂ = ((s : ℂ) + 1) * mass Ω a a at h
  have hnorm : ⟪a, a⟫_ℂ = ((‖a‖ ^ 2 : ℝ) : ℂ) :=
    (inner_self_eq_norm_sq_to_K a).trans (Complex.ofReal_pow _ _).symm
  rw [mass_self_eq_norm_sq_value, hnorm, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

include hΩM hb hinside hCb in
set_option maxHeartbeats 3800000 in
theorem scaled_solution_residue_gap {κ : ℝ} (hκ : 0 < κ) (K : Point)
    (hdet : (scaledPeriodMatrix hΩ χ outer κ κ K).det ≠ 0)
    (α : H1 Ω →L[ℂ] ℂ) (Dpart : H1 Ω →L[ℂ] dirichletEigenspace Ω (κ ^ 2))
    (Npart : H1 Ω →L[ℂ] neumannEigenspace Ω (κ ^ 2))
    (hparts : ∀ a : H1 Ω, a ∈ dirichletEigenspace Ω (κ ^ 2) → FirstOrderPair κ a (normalizedConjugate hΩ κ a) →
      normalizedConjugate hΩ κ a = α a • planeWaveH1 hΩ.2.2.1 (seedFrequency κ) + (Dpart a).val + (Npart a).val) :
    let a := scaledZeroPeriodWave hΩ χ outer κ κ K
    let η : ℂ := ((κ - K 0 : ℝ) : ℂ)
    let d := η • (Dpart a).val + (Complex.I * (K 1 : ℂ)) • a
    let n := η • (Npart a).val
    ‖H1.value Ω d‖ ^ 2 + (κ ^ 2 - ‖K‖ ^ 2) * ‖H1.value Ω a‖ ^ 2 = ‖H1.value Ω n‖ ^ 2 := by
  dsimp only
  let u (t : ℝ) := scaledZeroPeriodWave hΩ χ outer κ t K
  let a := u κ
  let e (t : ℝ) := planeWaveH1 hΩ.2.2.1 (seedFrequency t)
  let g (t : ℝ) := normalizedConjugate hΩ t (u t) - α a • e t
  let G (t : ℝ) := combinedConjugate t K (u t) (g t)
  let η : ℂ := ((κ - K 0 : ℝ) : ℂ)
  let d := η • (Dpart a).val + (Complex.I * (K 1 : ℂ)) • a
  let n := η • (Npart a).val
  have ha : a ∈ dirichletEigenspace Ω (κ ^ 2) := scaledZeroPeriodWave_center_mem hΩ χ outer K
  have hpair0 := scaledZeroPeriodWave_eventually_firstOrder hΩ χ outer hκ K hdet
  have hparts0 := hparts a ha hpair0.self_of_nhds
  have hpair : ∀ᶠ t : ℝ in 𝓝 κ, FirstOrderPair t (u t) (g t) := by
    filter_upwards [hpair0] with t ht
    simpa only [g, e, smul_zero, add_zero, neg_smul, sub_eq_add_neg] using
      ht.add ((firstOrderPair_zero_seed hΩ.2.2.1 t).smul (-α a))
  have hGsol : ∀ᶠ t : ℝ in 𝓝 κ, G t ∈ helmholtzSolutions Ω (t ^ 2) := by
    exact hpair.mono fun _ ht => combinedConjugate_mem_helmholtzSolutions ht K
  have haAnal := analyticAt_scaledZeroPeriodWave_parameter hΩ χ outer hκ K hdet
  have hgAnal : AnalyticAt ℝ g κ := by
    apply (analyticAt_normalizedConjugate_apply hΩ analyticAt_id haAnal).sub
    exact (((analyticAt_planeWaveH1 hΩ.2.2.1 _).comp (analyticAt_seedFrequency κ)).const_smul (c := α a))
  have hGAnal : AnalyticAt ℝ G κ := by
    have hη : AnalyticAt ℝ (fun t : ℝ => ((t - K 0 : ℝ) : ℂ)) κ :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
    exact (hη.smul hgAnal).add (haAnal.const_smul (c := Complex.I * (K 1 : ℂ)))
  have hGres : G κ = d + n := by
    have hg : g κ = (Dpart a).val + (Npart a).val := by
      change normalizedConjugate hΩ κ a - α a • e κ = _
      rw [hparts0]
      change α a • e κ + (Dpart a).val + (Npart a).val - α a • e κ = _
      abel
    change η • g κ + (Complex.I * (K 1 : ℂ)) • a = d + n
    rw [hg, smul_add]
    dsimp only [d, n]
    abel
  have hd : d ∈ dirichletEigenspace Ω (κ ^ 2) := Submodule.add_mem _ (Submodule.smul_mem _ _ (Dpart a).property)
    (Submodule.smul_mem _ _ ha)
  have hn : n ∈ neumannEigenspace Ω (κ ^ 2) := Submodule.smul_mem _ _ (Npart a).property
  have hD := hasDerivAt_energy_of_resonant_residue_waveNumber hκ hGAnal.differentiableAt hGsol hGres hd hn
  have haD := hasDerivAt_energy_of_resonant_residue_waveNumber (Ω := Ω) hκ haAnal.differentiableAt
    (scaledZeroPeriodWave_eventually_solution hΩ χ outer κ K) (show u κ = a + 0 by rw [add_zero]) ha
    ((neumannEigenspace Ω (κ ^ 2)).zero_mem)
  have haq : helmholtzForm Ω (κ ^ 2) a a = 0 := ha.2 a ha.1
  have hp' : HasDerivAt (fun t : ℝ => ((‖K‖ ^ 2 - t ^ 2 : ℝ) : ℂ)) (-(2 * κ : ℝ) : ℂ) κ := by
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * κ) κ := by
      simpa using hasDerivAt_pow 2 κ
    have hreal : HasDerivAt (fun t : ℝ => ‖K‖ ^ 2 - t ^ 2) (-(2 * κ)) κ :=
      hpow.const_sub (‖K‖ ^ 2)
    simpa only [Complex.ofReal_neg] using hreal.ofReal_comp
  have hEq : (fun t : ℝ => helmholtzForm Ω (t ^ 2) (G t) (G t)) =ᶠ[𝓝 κ]
      fun t => ((‖K‖ ^ 2 - t ^ 2 : ℝ) : ℂ) * helmholtzForm Ω (t ^ 2) (u t) (u t) := by
    filter_upwards [hpair] with t ht
    let c := ((t ^ 2 - κ ^ 2 : ℝ) : ℂ) • allComponentCoefficients outer 1 (zeroPeriodCoefficients hΩ χ outer κ t K)
    apply diagonal_conjugate_energy_of_trace hΩ χ outer hΩM hb hinside hCb K ht c
    rw [componentWaveLiftH1_smul]
    exact scaledZeroPeriodWave_trace hΩ χ outer κ t K
  have heq := hD.unique ((hp'.mul haD).congr_of_eventuallyEq hEq)
  change (2 * κ : ℝ) • (mass Ω d d - mass Ω n n) =
    (-(2 * κ : ℝ) : ℂ) * helmholtzForm Ω (κ ^ 2) a a +
      ((‖K‖ ^ 2 - κ ^ 2 : ℝ) : ℂ) * ((2 * κ : ℝ) • (mass Ω a a - mass Ω 0 0)) at heq
  rw [haq, mul_zero, zero_add, map_zero, sub_zero] at heq
  simp only [mass_self_eq_norm_sq_value, Complex.real_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul] at heq
  have h := Complex.ofReal_injective heq
  have hc : 2 * κ ≠ 0 := by positivity
  have hn' : ‖H1.value Ω d‖ ^ 2 - ‖H1.value Ω n‖ ^ 2 =
      (‖K‖ ^ 2 - κ ^ 2) * ‖H1.value Ω a‖ ^ 2 := by
    apply mul_left_cancel₀ hc
    simpa only [mul_left_comm (‖K‖ ^ 2 - κ ^ 2) (2 * κ)] using h
  change ‖H1.value Ω d‖ ^ 2 + (κ ^ 2 - ‖K‖ ^ 2) * ‖H1.value Ω a‖ ^ 2 = ‖H1.value Ω n‖ ^ 2
  linear_combination hn'

include hΩM hb hinside hCb in
set_option maxHeartbeats 2900000 in
theorem exists_dense_scaledZeroPeriodWave_center_eq_zero {κ : ℝ} (hκ : 0 < κ)
    (seed : ThresholdSeed hΩ χ outer (κ ^ 2)) (hseed : seed.K = seedFrequency κ)
    (hindex : NegativeIndexAtMost (helmholtzForm Ω (κ ^ 2)) (helmholtzSolutions Ω (κ ^ 2)) 1) :
    ∃ U : Set Point, IsOpen U ∧ Dense U ∧ ∀ K ∈ U, (scaledPeriodMatrix hΩ χ outer κ κ K).det ≠ 0 ∧
      scaledZeroPeriodWave hΩ χ outer κ κ K = 0 := by
  classical
  let m (K : Point) := scaledPeriodMatrix hΩ χ outer κ κ K
  let f (K : Point) := scaledOuterPeriod hΩ χ outer κ κ K
  let e (C : exteriorComponents (Ω : Set Point)) (K : Point) := elementaryScaledWave hΩ χ κ κ K C
  have hA (i j : innerComponents outer) : AnalyticOnNhd ℝ (fun K => m K i j) univ := fun K _ =>
    analyticAt_scaledPeriodMatrix_center hΩ χ outer κ K i j
  have hf (i : innerComponents outer) : AnalyticOnNhd ℝ (fun K => f K i) univ := fun K _ =>
    ((PiLp.proj 2 (fun _ : innerComponents outer => ℂ) i : PeriodSpace outer →L[ℝ] ℂ).analyticAt _).comp
      (analyticAt_scaledPeriodColumn_center hΩ χ outer κ K outer)
  have hE (C : exteriorComponents (Ω : Set Point)) : AnalyticOnNhd ℝ (e C) univ := fun K _ =>
    (analyticAt_elementaryScaledWave hΩ χ κ K C).comp (analyticAt_const.prod analyticAt_id)
  have hdet : (m (seedFrequency κ)).det ≠ 0 :=
    scaledPeriodMatrix_det_ne_zero_seed hΩ χ outer hΩM hb hinside hCb hκ seed hseed hindex
  have hm : AnalyticAt ℝ (fun K => (m K).det) (seedFrequency κ) := analyticAt_matrix_det fun i j => hA i j _ (mem_univ _)
  have hnb : {K : Point | (m K).det ≠ 0} ∈ 𝓝 (seedFrequency κ) :=
    hm.continuousAt (isOpen_ne.mem_nhds hdet : {z : ℂ | z ≠ 0} ∈ 𝓝 _)
  obtain ⟨α, Dpart, Npart, hparts⟩ := exists_conjugateResidueMaps hΩ χ outer hκ seed hseed hindex
  let T := (H1.value Ω).comp ((neumannEigenspace Ω (κ ^ 2)).subtypeL.comp Npart)
  let γ := ‖T‖ ^ 2 * (κ ^ 2 + 1)
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  obtain ⟨O, hO, hOne, hOsub, hgap⟩ := exists_open_frequency_region hκ hγ hnb
  apply exists_dense_periodResidue_eq_zero m f (e outer) (fun j => e j.val) hA hf (hE outer)
    (fun j => hE j.val) hdet hO hOne
  intro K hK
  have hdetK : (m K).det ≠ 0 := (hOsub hK).1
  refine ⟨hdetK, ?_⟩
  let a := scaledZeroPeriodWave hΩ χ outer κ κ K
  let η : ℝ := κ - K 0
  let d := (η : ℂ) • (Dpart a).val + (Complex.I * (K 1 : ℂ)) • a
  let n := (η : ℂ) • (Npart a).val
  have ha : a ∈ dirichletEigenspace Ω (κ ^ 2) := scaledZeroPeriodWave_center_mem hΩ χ outer K
  have he : ‖H1.value Ω d‖ ^ 2 + (κ ^ 2 - ‖K‖ ^ 2) * ‖H1.value Ω a‖ ^ 2 = ‖H1.value Ω n‖ ^ 2 :=
    scaled_solution_residue_gap hΩ χ outer hΩM hb hinside hCb hκ K hdetK α Dpart Npart hparts
  have hbound : ‖T a‖ ^ 2 ≤ γ * ‖H1.value Ω a‖ ^ 2 := by
    calc
      _ ≤ (‖T‖ * ‖a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm a) _
      _ = _ := by simp only [γ, mul_pow, norm_sq_of_dirichletEigenspace a ha, mul_assoc]
  have hn : ‖H1.value Ω n‖ ^ 2 = η ^ 2 * ‖T a‖ ^ 2 := by
    change ‖H1.value Ω ((η : ℂ) • (Npart a).val)‖ ^ 2 = η ^ 2 * ‖H1.value Ω (Npart a).val‖ ^ 2
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  change a = 0
  by_contra hne
  have ha₀ : 0 < ‖H1.value Ω a‖ ^ 2 := pow_pos (norm_pos_iff.mpr (fun h => hne (H1.value_injective Ω (by simpa using h)))) _
  have h₁ : (κ ^ 2 - ‖K‖ ^ 2) * ‖H1.value Ω a‖ ^ 2 ≤ ‖H1.value Ω n‖ ^ 2 := he ▸ le_add_of_nonneg_left (sq_nonneg _)
  have h₂ : ‖H1.value Ω n‖ ^ 2 ≤ (γ * η ^ 2) * ‖H1.value Ω a‖ ^ 2 := by
    rw [hn, mul_comm γ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
  exact (not_lt_of_ge (h₁.trans h₂)) (mul_lt_mul_of_pos_right (hgap K hK) ha₀)

end PlanarEigenvalueComparison
