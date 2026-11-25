module

public import PlanarEigenvalueComparison.WaveTraceUniqueness
public import PlanarEigenvalueComparison.OuterCauchy
public import PlanarEigenvalueComparison.FilledDomain
public import PlanarEigenvalueComparison.SeedSelection
public import PlanarEigenvalueComparison.SmoothZeroTrace

/-! # Choosing a seed using the trace on the unbounded exterior component -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

/-- The trace class of the cutoff times the given function. -/
def componentTrace (χ : ComponentCutoffs (Ω : Set Point)) (C : exteriorComponents (Ω : Set Point)) :
    H1 Ω →ₗ[ℂ] (H1 Ω ⧸ H10 Ω) := (H10 Ω).mkQ.comp (cutComponent χ C).toLinearMap

theorem componentTrace_eq_zero_iff (χ : ComponentCutoffs (Ω : Set Point)) (C : exteriorComponents (Ω : Set Point))
    (u : H1 Ω) : componentTrace χ C u = 0 ↔ cutComponent χ C u ∈ H10 Ω := Submodule.Quotient.mk_eq_zero _

theorem componentTrace_of_mem_H10 (χ : ComponentCutoffs (Ω : Set Point)) (C : exteriorComponents (Ω : Set Point))
    {u : H1 Ω} (hu : u ∈ H10 Ω) : componentTrace χ C u = 0 :=
  (componentTrace_eq_zero_iff χ C u).mpr (cutComponent_mem_H10 χ C hu)

set_option maxHeartbeats 2250000 in
theorem componentTrace_componentWaveLift (hΩ : IsAdmissible Ω) [Fintype (exteriorComponents (Ω : Set Point))]
    (χ : ComponentCutoffs (Ω : Set Point)) (outer : exteriorComponents (Ω : Set Point))
    (c : exteriorComponents (Ω : Set Point) → ℂ) (K : Point) {u : H1 Ω}
    (hu : u - componentWaveLiftH1 χ outer c K hΩ.2.2.1 ∈ H10 Ω) :
    componentTrace χ outer u = c outer • componentTrace χ outer (planeWaveH1 hΩ.2.2.1 K) := by
  let hb := hΩ.2.2.1
  let b := componentWaveLiftH1 χ outer c K hb
  let e := planeWaveH1 hb K
  let A := componentTrace χ outer
  have he : A u = A b := by
    have hz := componentTrace_of_mem_H10 χ outer hu
    change A (u - b) = 0 at hz
    rwa [map_sub, sub_eq_zero] at hz
  have hcut : cutComponent χ outer (b - c outer • e) ∈ H10 Ω := by
    dsimp only [b, componentWaveLiftH1, e]
    rw [planeWaveH1_eq_smoothOnBoundedH1, smul_smoothOnBoundedH1, sub_smoothOnBoundedH1,
      cutComponent_smoothOnBoundedH1]
    apply smoothOnBoundedH1_mem_H10_of_vanishing
    intro p hp
    obtain ⟨C, hC, hpC⟩ := exists_exteriorComponent_of_mem_frontier hΩ hp
    let j : exteriorComponents (Ω : Set Point) := ⟨C, hC⟩
    by_cases hj : j = outer
    · have h : componentWaveLift χ outer c K =ᶠ[𝓝 p] fun x => c outer * planeWave K x :=
        componentWaveLift_eventuallyEq_on_frontier χ outer outer c K (hj ▸ hpC)
      filter_upwards [h] with x hx
      simp [hx]
    · have hχ : χ.cutoff outer =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h =>
        Set.disjoint_left.mp (χ.disjoint_support outer j hj) h (frontier_subset_closure hpC))
      filter_upwards [hχ] with x hx
      simp [hx]
  have hz := (componentTrace_eq_zero_iff χ outer (b - c outer • e)).mpr hcut
  change A (b - c outer • e) = 0 at hz
  rw [map_sub, sub_eq_zero, map_smul] at hz
  exact he.trans hz

theorem le_filledDomain (outer : exteriorComponents (Ω : Set Point)) :
    Ω ≤ (⟨exterior (outer : Set Point), isOpen_exterior _⟩ : Opens Point) := by
  intro x hx hxC
  exact exteriorComponent_closure_subset_compl Ω.isOpen outer.property hxC hx

private def globallySmoothClasses (M : Opens Point) (hb : Bornology.IsBounded (M : Set Point)) : Submodule ℂ (H1 M) where
  carrier := {u | ∃ (f : Point → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f), u = smoothOnBoundedH1 hb hf}
  zero_mem' := by
    refine ⟨0, contDiff_const, ?_⟩
    apply H1.value_injective M
    rw [map_zero]
    exact Lp.ext ((Lp.coeFn_zero ℂ 2 (volume.restrict (M : Set Point))).trans
      (value_smoothOnBoundedH1_ae hb (contDiff_const (c := (0 : ℂ)))).symm)
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, add_smoothOnBoundedH1 hb hf hg⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    exact ⟨fun x => c * f x, contDiff_const.mul hf, smul_smoothOnBoundedH1 hb hf c⟩

set_option maxHeartbeats 3150000 in
private theorem smooth_mem_H10_filled_of_componentTrace_zero (hΩ : IsAdmissible Ω)
    (χ : ComponentCutoffs (Ω : Set Point)) (outer : exteriorComponents (Ω : Set Point))
    (hCu : ¬ Bornology.IsBounded (outer : Set Point))
    {f : Point → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (h : componentTrace χ outer (smoothOnBoundedH1 hΩ.2.2.1 hf) = 0) :
    let O : Opens Point := ⟨exterior (outer : Set Point), isOpen_exterior _⟩
    smoothOnBoundedH1 (Ω := O) (bounded_exterior_of_unbounded_exteriorComponent hΩ.2.2.1 outer.property hCu) hf ∈ H10 O := by
  dsimp only
  let O : Opens Point := ⟨exterior (outer : Set Point), isOpen_exterior _⟩
  let hb : Bornology.IsBounded (O : Set Point) :=
    bounded_exterior_of_unbounded_exteriorComponent hΩ.2.2.1 outer.property hCu
  let hΩO : Ω ≤ O := le_filledDomain outer
  let F := smoothOnBoundedH1 hb hf
  let f₁ (x : Point) := (χ.cutoff outer x : ℂ) * f x
  let f₂ (x : Point) := f x - f₁ x
  have hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁ := (Complex.ofRealCLM.contDiff.comp (χ.smooth outer)).mul hf
  have hf₂ : ContDiff ℝ (⊤ : ℕ∞) f₂ := hf.sub hf₁
  have hχ : cutComponent χ outer (smoothOnBoundedH1 hΩ.2.2.1 hf) ∈ H10 Ω :=
    (componentTrace_eq_zero_iff χ outer _).mp h
  rw [cutComponent_smoothOnBoundedH1] at hχ
  let w : H10 Ω := ⟨smoothOnBoundedH1 hΩ.2.2.1 hf₁, hχ⟩
  have hf₁₀ (x : Point) (hx : x ∈ (O : Set Point)) (hxΩ : x ∉ (Ω : Set Point)) : f₁ x = 0 := by
    obtain ⟨D, hD, hxD⟩ := belongs_to_closure_exteriorComponent hΩ.1 hΩ.2.1.nonempty hΩ.2.2.1 hΩ.2.2.2 hxΩ
    have hD₀ : (⟨D, hD⟩ : exteriorComponents (Ω : Set Point)) ≠ outer := fun he => hx (he ▸ hxD)
    simp [f₁, χ.eq_zero_of_mem_other outer ⟨D, hD⟩ hD₀ hxD]
  have h₁ : smoothOnBoundedH1 hb hf₁ = (extendH10 hΩO w : H1 O) := by
    apply H1.value_injective O
    change H1.value O (smoothOnBoundedH1 hb hf₁) = H10.value O (extendH10 hΩO w)
    rw [value_extendH10]
    apply Lp.ext
    have hval : ∀ᵐ x ∂volume.restrict (O : Set Point), x ∈ (Ω : Set Point) → H10.value Ω w x = f₁ x := by
      apply (ae_restrict_iff' Ω.isOpen.measurableSet).mp
      rw [Measure.restrict_restrict_of_subset hΩO]
      exact value_smoothOnBoundedH1_ae hΩ.2.2.1 hf₁
    filter_upwards [value_smoothOnBoundedH1_ae hb hf₁, extendL2_ae hΩO (H10.value Ω w), hval,
      ae_restrict_mem O.isOpen.measurableSet] with x hx hy hvalx hxO
    rw [hx, hy]
    by_cases hxΩ : x ∈ (Ω : Set Point)
    · rw [indicator_of_mem hxΩ, hvalx hxΩ]
    · rw [indicator_of_notMem hxΩ, hf₁₀ x hxO hxΩ]
  have hzero (p : Point) (hp : p ∈ frontier (O : Set Point)) : f₂ =ᶠ[𝓝 p] 0 := by
    change p ∈ frontier (closure (outer : Set Point))ᶜ at hp
    rw [frontier_compl] at hp
    filter_upwards [χ.near_frontier outer p (frontier_closure_subset hp)] with x hx
    simp [f₂, f₁, hx]
  let φ := testOfVanishingNearBoundary hb hf₂ hzero
  have h₂ : smoothOnBoundedH1 hb hf₂ = H1.ofTest φ := by
    apply H1.value_injective O
    rw [H1.value_ofTest]
    apply Lp.ext
    filter_upwards [value_smoothOnBoundedH1_ae hb hf₂, (test_memLp φ).coeFn_toLp,
      ae_restrict_mem O.isOpen.measurableSet] with x hx hy hz
    rw [hx, hy, testOfVanishingNearBoundary_apply _ _ _ hz]
  have he : F = smoothOnBoundedH1 hb hf₁ + smoothOnBoundedH1 hb hf₂ := by
    rw [add_smoothOnBoundedH1]
    apply H1.value_injective O
    apply Lp.ext
    filter_upwards [value_smoothOnBoundedH1_ae hb hf, value_smoothOnBoundedH1_ae hb (hf₁.add hf₂)] with x hx hy
    rw [show H1.value O F x = f x from hx, hy]
    change f x = f₁ x + (f x - f₁ x)
    abel
  change F ∈ H10 O
  rw [he, h₁, h₂]
  exact Submodule.add_mem _ (extendH10 hΩO w).property (H1.ofTest_mem_H10 _)

set_option maxHeartbeats 2000000 in
/-- The outer trace of some plane wave is outside the corresponding
traces of the Neumann eigenspace. -/
theorem exists_outer_seed (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point))
    (outer : exteriorComponents (Ω : Set Point)) (hCu : ¬ Bornology.IsBounded (outer : Set Point))
    {s : ℝ} (hs : 0 < s) : ∃ K : Point, ‖K‖ ^ 2 = s ∧
      componentTrace χ outer (planeWaveH1 hΩ.2.2.1 K) ∉ (neumannEigenspace Ω s).map (componentTrace χ outer) := by
  let O : Opens Point := ⟨exterior (outer : Set Point), isOpen_exterior _⟩
  have hO : IsAdmissible (O : Set Point) := isAdmissible_filled_domain hΩ outer.property hCu
  let A := componentTrace χ outer
  let N := neumannEigenspace Ω s
  let T := A.comp (restrictH1 (le_filledDomain outer)).toLinearMap
  let E := globallySmoothClasses O hO.2.2.1
  let _ : CompleteSpace (⊤ : Submodule ℂ (H1 Ω)) :=
    (isClosed_univ : IsClosed (Set.univ : Set (H1 Ω))).isComplete.completeSpace_coe
  let _ : Module.Finite ℂ N := finite_weakEigenspace
    (formInclusion_isCompact ⊤ hΩ.2.2.1 hΩ.2.2.2) s
  let _ : Module.Finite ℂ (N.map A) := Module.Finite.map N A
  obtain ⟨K, hK, htr⟩ := exists_planeWave_trace_outside_finite hO hs T (N.map A) E
    (fun K _ => ⟨planeWave K, contDiff_planeWave K, planeWaveH1_eq_smoothOnBoundedH1 hO.2.2.1 K⟩) (by
      rintro _ _ ⟨f, hf, rfl⟩ hz
      change A (restrictH1 (le_filledDomain outer) (smoothOnBoundedH1 hO.2.2.1 hf)) = 0 at hz
      rw [restrictH1_smoothOnBoundedH1 _ _ hΩ.2.2.1] at hz
      exact smooth_mem_H10_filled_of_componentTrace_zero hΩ χ outer hCu hf hz)
  refine ⟨K, hK, ?_⟩
  change A (restrictH1 (le_filledDomain outer) (planeWaveH1 hO.2.2.1 K)) ∉ N.map A at htr
  rwa [planeWaveH1_eq_smoothOnBoundedH1 hO.2.2.1, restrictH1_smoothOnBoundedH1 _ _ hΩ.2.2.1,
    ← planeWaveH1_eq_smoothOnBoundedH1] at htr

end PlanarEigenvalueComparison
