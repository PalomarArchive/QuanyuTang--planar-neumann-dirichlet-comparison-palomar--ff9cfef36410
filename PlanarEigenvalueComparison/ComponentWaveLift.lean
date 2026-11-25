module

public import PlanarEigenvalueComparison.ComponentCutoffs
import Mathlib.Tactic.Ring

/-! # Smooth lifts of the plane-wave boundary data on every component -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace Topology

namespace PlanarEigenvalueComparison

variable {Ω M : Opens Point}
variable [Fintype (exteriorComponents (Ω : Set Point))]

/-- A global smooth lift with the prescribed multiple of the wave on
each exterior component, including the unbounded one. -/
def componentWaveLift (χ : ComponentCutoffs (Ω : Set Point))
    (outer : exteriorComponents (Ω : Set Point)) (c : exteriorComponents (Ω : Set Point) → ℂ)
    (K x : Point) : ℂ :=
  (c outer + ∑ C, (c C - c outer) * (χ.cutoff C x : ℂ)) * planeWave K x

theorem contDiff_componentWaveLift (χ : ComponentCutoffs (Ω : Set Point))
    (outer : exteriorComponents (Ω : Set Point)) (c : exteriorComponents (Ω : Set Point) → ℂ) (K : Point) :
    ContDiff ℝ (⊤ : ℕ∞) (componentWaveLift χ outer c K) := by
  unfold componentWaveLift
  apply ContDiff.mul _ (contDiff_planeWave K)
  apply contDiff_const.add
  apply ContDiff.sum
  intro C _
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (χ.smooth C))

private theorem componentWaveLift_eq_of_cutoffs (χ : ComponentCutoffs (Ω : Set Point))
    (outer C : exteriorComponents (Ω : Set Point)) (c : exteriorComponents (Ω : Set Point) → ℂ)
    (K x : Point) (hC : C ≠ outer → χ.cutoff C x = 1)
    (hD : ∀ D, D ≠ C → χ.cutoff D x = 0) :
    componentWaveLift χ outer c K x = c C * planeWave K x := by
  classical
  unfold componentWaveLift
  rw [Finset.sum_eq_single C]
  · by_cases he : C = outer
    · simp [he]
    · rw [hC he, Complex.ofReal_one, mul_one]
      ring
  · intro D _ hd
    rw [hD D hd, Complex.ofReal_zero, mul_zero]
  · simp

theorem componentWaveLift_eq_on_component (χ : ComponentCutoffs (Ω : Set Point))
    (outer C : exteriorComponents (Ω : Set Point))
    (hCb : ∀ D : exteriorComponents (Ω : Set Point), D ≠ outer → Bornology.IsBounded (D : Set Point))
    (c : exteriorComponents (Ω : Set Point) → ℂ) (K : Point) {x : Point} (hx : x ∈ (C : Set Point)) :
    componentWaveLift χ outer c K x = c C * planeWave K x :=
  componentWaveLift_eq_of_cutoffs χ outer C c K x (fun he => χ.inside_bounded C (hCb C he) x hx)
    (fun D hD => χ.eq_zero_of_mem_other D C hD.symm (subset_closure hx))

set_option maxHeartbeats 900000 in
theorem componentWaveLift_eventuallyEq_on_frontier (χ : ComponentCutoffs (Ω : Set Point))
    (outer C : exteriorComponents (Ω : Set Point)) (c : exteriorComponents (Ω : Set Point) → ℂ)
    (K : Point) {p : Point} (hp : p ∈ frontier (C : Set Point)) :
    componentWaveLift χ outer c K =ᶠ[𝓝 p] fun x => c C * planeWave K x := by
  classical
  have hOther (D : exteriorComponents (Ω : Set Point)) (hDC : D ≠ C) : χ.cutoff D =ᶠ[𝓝 p] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => (Set.disjoint_left.mp (χ.disjoint_support D C hDC.symm)) h
      (frontier_subset_closure hp))
  have hAll : ∀ᶠ y in 𝓝 p, ∀ D : exteriorComponents (Ω : Set Point), D ≠ C → χ.cutoff D y = 0 := by
    apply Filter.eventually_all.mpr
    intro D
    by_cases hd : D = C
    · simp [hd]
    · exact (hOther D hd).mono (fun _ hh _ => hh)
  filter_upwards [χ.near_frontier C p hp, hAll] with x hx hAllX
  exact componentWaveLift_eq_of_cutoffs χ outer C c K x (fun _ => hx) hAllX

/-- The lift, interpreted as a form-domain vector on a bounded open set. -/
@[expose]
def componentWaveLiftH1 (χ : ComponentCutoffs (Ω : Set Point))
    (outer : exteriorComponents (Ω : Set Point)) (c : exteriorComponents (Ω : Set Point) → ℂ)
    (K : Point) (hb : Bornology.IsBounded (M : Set Point)) : H1 M :=
  smoothOnBoundedH1 hb (contDiff_componentWaveLift χ outer c K)

theorem componentWaveLiftH1_one (χ : ComponentCutoffs (Ω : Set Point))
    (outer : exteriorComponents (Ω : Set Point)) (K : Point) (hb : Bornology.IsBounded (M : Set Point)) :
    componentWaveLiftH1 χ outer (fun _ => 1) K hb = planeWaveH1 hb K := by
  apply H1.value_injective M
  apply Lp.ext
  filter_upwards [value_smoothOnBoundedH1_ae hb (contDiff_componentWaveLift χ outer (fun _ => 1) K),
    value_planeWaveH1_ae hb K] with x h₁ h₂
  have he : componentWaveLift χ outer (fun _ => 1) K x = planeWave K x := by simp [componentWaveLift]
  exact (h₁.trans he).trans h₂.symm

theorem restrictH1_componentWaveLiftH1 (hΩM : Ω ≤ M) (χ : ComponentCutoffs (Ω : Set Point))
    (outer : exteriorComponents (Ω : Set Point)) (c : exteriorComponents (Ω : Set Point) → ℂ) (K : Point)
    (hb : Bornology.IsBounded (M : Set Point)) (hbΩ : Bornology.IsBounded (Ω : Set Point)) :
    restrictH1 hΩM (componentWaveLiftH1 χ outer c K hb) = componentWaveLiftH1 χ outer c K hbΩ := by
  apply H1.value_injective Ω
  rw [value_restrictH1]
  apply Lp.ext
  exact ((restrictL2_ae hΩM _).trans (ae_restrict_of_ae_restrict_of_subset hΩM
    (value_smoothOnBoundedH1_ae hb (contDiff_componentWaveLift χ outer c K)))).trans
    (value_smoothOnBoundedH1_ae hbΩ (contDiff_componentWaveLift χ outer c K)).symm

theorem componentWaveLiftH1_smul (χ : ComponentCutoffs (Ω : Set Point))
    (outer : exteriorComponents (Ω : Set Point)) (c : exteriorComponents (Ω : Set Point) → ℂ) (K : Point)
    (hb : Bornology.IsBounded (M : Set Point)) (a : ℂ) :
    componentWaveLiftH1 χ outer (a • c) K hb = a • componentWaveLiftH1 χ outer c K hb := by
  apply H1.value_injective M
  rw [map_smul]
  apply Lp.ext
  filter_upwards [value_smoothOnBoundedH1_ae hb (contDiff_componentWaveLift χ outer (a • c) K),
    value_smoothOnBoundedH1_ae hb (contDiff_componentWaveLift χ outer c K),
    Lp.coeFn_smul a (H1.value M (componentWaveLiftH1 χ outer c K hb))] with x hf hg hs
  rw [show H1.value M (componentWaveLiftH1 χ outer (a • c) K hb) x = _ from hf, hs, Pi.smul_apply, smul_eq_mul,
    show H1.value M (componentWaveLiftH1 χ outer c K hb) x = _ from hg]
  simp only [componentWaveLift, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_assoc, ← Finset.mul_sum, ← mul_add]

set_option maxHeartbeats 1700000 in
theorem componentWaveLiftH1_sub_outer_mem_H10 (χ : ComponentCutoffs (Ω : Set Point))
    (outer : exteriorComponents (Ω : Set Point)) (c : exteriorComponents (Ω : Set Point) → ℂ) (K : Point)
    (hb : Bornology.IsBounded (M : Set Point)) (hinside : exterior (outer : Set Point) ⊆ (M : Set Point)) :
    componentWaveLiftH1 χ outer c K hb - c outer • planeWaveH1 hb K ∈ H10 M := by
  classical
  let f := componentWaveLift χ outer c K
  let d (x : Point) := f x - c outer * planeWave K x
  let T := ⋃ C : {C : exteriorComponents (Ω : Set Point) // C ≠ outer}, tsupport (χ.cutoff C.val)
  have hT : IsCompact T := isCompact_iUnion fun C => χ.compact C.val
  have hTM : T ⊆ (M : Set Point) := by
    intro x hx
    obtain ⟨C, hxC⟩ := mem_iUnion.mp hx
    exact hinside (fun hm => (Set.disjoint_left.mp (χ.disjoint_support C.val outer (Ne.symm C.property))) hxC hm)
  have hd : tsupport d ⊆ T := closure_minimal (fun x hx => by
    by_contra hnot
    apply hx
    change componentWaveLift χ outer c K x - c outer * planeWave K x = 0
    have he (C : exteriorComponents (Ω : Set Point)) : (c C - c outer) * (χ.cutoff C x : ℂ) = 0 := by
      by_cases he : C = outer
      · simp [he]
      · have hd : x ∉ tsupport (χ.cutoff C) := fun h => hnot (mem_iUnion.mpr ⟨⟨C, he⟩, h⟩)
        simp [image_eq_zero_of_notMem_tsupport hd]
    simp [componentWaveLift, he]) hT.isClosed
  let φ : 𝓓(M, ℂ) := ⟨d, (contDiff_componentWaveLift χ outer c K).sub (contDiff_const.mul (contDiff_planeWave K)),
    hT.of_isClosed_subset (isClosed_tsupport _) hd, hd.trans hTM⟩
  have he : componentWaveLiftH1 χ outer c K hb - c outer • planeWaveH1 hb K = H1.ofTest φ := by
    apply H1.value_injective M
    rw [map_sub, map_smul, H1.value_ofTest]
    apply Lp.ext
    filter_upwards [value_smoothOnBoundedH1_ae hb (contDiff_componentWaveLift χ outer c K),
      value_planeWaveH1_ae hb K, (test_memLp φ).coeFn_toLp,
      Lp.coeFn_smul (c outer) (H1.value M (planeWaveH1 hb K)),
      Lp.coeFn_sub (H1.value M (componentWaveLiftH1 χ outer c K hb)) (c outer • H1.value M (planeWaveH1 hb K))]
      with x hx hy hz hs ht
    rw [ht, Pi.sub_apply, hs, Pi.smul_apply, show H1.value M (componentWaveLiftH1 χ outer c K hb) x = _ from hx, hy, hz]
    rfl
  rw [he]
  exact H1.ofTest_mem_H10 φ

end PlanarEigenvalueComparison
