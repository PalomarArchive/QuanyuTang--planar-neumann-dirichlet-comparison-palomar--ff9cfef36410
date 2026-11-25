module

public import PlanarEigenvalueComparison.FrequencyMonomials
public import PlanarEigenvalueComparison.GeometricKernel
public import PlanarEigenvalueComparison.FourierContinuity
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-! # Hilbert-space realization of the geometric mass kernel -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter Set TopologicalSpace
open scoped InnerProductSpace Topology

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

/-- The degree-`r` family of weighted plane waves. -/
abbrev FourierMassDegree (Ω : Opens Point) (r : ℕ) := PiLp 2 (fun _ : Fin r → Fin 2 => L2 Ω)

/-- The Hilbert sum of the finite degree spaces. -/
abbrev FourierMassSpace (Ω : Opens Point) := lp (FourierMassDegree Ω) 2

def fourierMassDegree (hb : Bornology.IsBounded (Ω : Set Point)) (s : ℝ) (η : Point) (r : ℕ) :
    FourierMassDegree Ω r :=
  WithLp.toLp 2 fun α => ((Real.sqrt (s⁻¹ ^ (r + 1)) * frequencyMonomial α η : ℝ) : ℂ) •
    H1.value Ω (planeWaveH1 hb (angularFrequency η))

theorem fourierMassDegree_apply (hb : Bornology.IsBounded (Ω : Set Point)) (s : ℝ) (η : Point) (r : ℕ)
    (α : Fin r → Fin 2) : fourierMassDegree hb s η r α =
      ((Real.sqrt (s⁻¹ ^ (r + 1)) * frequencyMonomial α η : ℝ) : ℂ) •
        H1.value Ω (planeWaveH1 hb (angularFrequency η)) := rfl

set_option maxHeartbeats 1150000 in
theorem inner_fourierMassDegree (hb : Bornology.IsBounded (Ω : Set Point)) {s : ℝ}
    (hs : 0 < s) (η ζ : Point) (r : ℕ) :
    ⟪fourierMassDegree hb s η r, fourierMassDegree hb s ζ r⟫_ℂ =
      ((s⁻¹ ^ (r + 1) * ⟪angularFrequency η, angularFrequency ζ⟫_ℝ ^ r : ℝ) : ℂ) *
        mass Ω (planeWaveH1 hb (angularFrequency η)) (planeWaveH1 hb (angularFrequency ζ)) := by
  let M := mass Ω (planeWaveH1 hb (angularFrequency η)) (planeWaveH1 hb (angularFrequency ζ))
  let c := s⁻¹ ^ (r + 1)
  have hcs : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt (by dsimp [c]; positivity)
  rw [PiLp.inner_apply]
  have he (α : Fin r → Fin 2) :
      ⟪fourierMassDegree hb s η r α, fourierMassDegree hb s ζ r α⟫_ℂ =
        ((c * (frequencyMonomial α η * frequencyMonomial α ζ) : ℝ) : ℂ) * M := by
    simp only [fourierMassDegree_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal, M]
    rw [← mul_assoc, ← Complex.ofReal_mul]
    exact congrArg (fun t : ℝ => (t : ℂ) * M) (by
      change (Real.sqrt c * frequencyMonomial α ζ) * (Real.sqrt c * frequencyMonomial α η) = _
      calc
        _ = (Real.sqrt c * Real.sqrt c) * (frequencyMonomial α η * frequencyMonomial α ζ) := by ring
        _ = _ := by rw [hcs])
  simp_rw [he]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum, sum_frequencyMonomial_mul]

private theorem norm_sq_fourierMassDegree (hb : Bornology.IsBounded (Ω : Set Point)) {s : ℝ}
    (hs : 0 < s) (η : Point) (r : ℕ) : ‖fourierMassDegree hb s η r‖ ^ 2 =
      s⁻¹ ^ (r + 1) * frequencyEnergy η ^ r * ‖H1.value Ω (planeWaveH1 hb (angularFrequency η))‖ ^ 2 := by
  have hself (u : L2 Ω) : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) :=
    (inner_self_eq_norm_sq_to_K u).trans (Complex.ofReal_pow _ _).symm
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_fourierMassDegree hb hs, real_inner_self_eq_norm_sq,
    ← frequencyEnergy, mass_apply, hself, ← Complex.ofReal_mul]
  rfl

set_option maxHeartbeats 920000 in
private theorem memℓp_fourierMassDegree (hb : Bornology.IsBounded (Ω : Set Point)) {s : ℝ}
    (hs : 0 < s) (η : (lowFrequencies s : Set Point)) : Memℓp (fourierMassDegree hb s η) 2 := by
  let z := frequencyEnergy η
  have hz : z < s := η.property
  have hratio : z / s < 1 := (div_lt_iff₀ hs).mpr (by simpa using hz)
  have hseries : Summable (fun r : ℕ => (z / s) ^ r) :=
    summable_geometric_of_lt_one (div_nonneg (sq_nonneg _) hs.le) hratio
  apply memℓp_gen
  have he (r : ℕ) : s⁻¹ ^ (r + 1) * z ^ r = s⁻¹ * (z / s) ^ r := by
    rw [div_eq_mul_inv, mul_pow, pow_succ]
    ring
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_sq_fourierMassDegree hb hs]
  change Summable (fun r : ℕ => s⁻¹ ^ (r + 1) * z ^ r * ‖H1.value Ω (planeWaveH1 hb (angularFrequency η))‖ ^ 2)
  simp_rw [he]
  exact (hseries.mul_left s⁻¹).mul_right (‖H1.value Ω (planeWaveH1 hb (angularFrequency η))‖ ^ 2)

/-- Feature vector whose inner products are the geometric mass kernel. -/
@[no_expose]
def fourierMassFeature (hb : Bornology.IsBounded (Ω : Set Point)) {s : ℝ}
    (hs : 0 < s) (η : (lowFrequencies s : Set Point)) : FourierMassSpace Ω :=
  ⟨fourierMassDegree hb s η, memℓp_fourierMassDegree hb hs η⟩

private theorem fourierMassFeature_apply_aux (hb : Bornology.IsBounded (Ω : Set Point)) {s : ℝ}
    (hs : 0 < s) (η : (lowFrequencies s : Set Point)) (r : ℕ) :
    fourierMassFeature hb hs η r = fourierMassDegree hb s η r := rfl

theorem fourierMassFeature_apply (hb : Bornology.IsBounded (Ω : Set Point)) {s : ℝ}
    (hs : 0 < s) (η : (lowFrequencies s : Set Point)) (r : ℕ) :
    fourierMassFeature hb hs η r = fourierMassDegree hb s η r := fourierMassFeature_apply_aux hb hs η r

set_option maxHeartbeats 1500000 in
theorem inner_fourierMassFeature (hb : Bornology.IsBounded (Ω : Set Point)) {s : ℝ}
    (hs : 0 < s) (η ζ : (lowFrequencies s : Set Point)) :
    ⟪fourierMassFeature hb hs η, fourierMassFeature hb hs ζ⟫_ℂ =
      geometricKernel s (angularFrequency η) (angularFrequency ζ) *
        mass Ω (planeWaveH1 hb (angularFrequency η)) (planeWaveH1 hb (angularFrequency ζ)) := by
  let z := ⟪angularFrequency η, angularFrequency ζ⟫_ℝ
  let M := mass Ω (planeWaveH1 hb (angularFrequency η)) (planeWaveH1 hb (angularFrequency ζ))
  have hz : |z| < s := abs_inner_lt_of_mem_frequencyDisk η.property ζ.property
  have hsum : HasSum (fun r : ℕ => ⟪fourierMassFeature hb hs η r, fourierMassFeature hb hs ζ r⟫_ℂ)
      ⟪fourierMassFeature hb hs η, fourierMassFeature hb hs ζ⟫_ℂ := lp.hasSum_inner _ _
  have h₁ := hsum.tendsto_sum_nat
  have h₂ : Tendsto (fun n => (geometricPartial s z n : ℂ) * M) atTop
      (𝓝 (geometricKernel s (angularFrequency η) (angularFrequency ζ) * M)) :=
    ((Complex.continuous_ofReal.tendsto _).comp (tendsto_geometricPartial hs hz)).mul_const _
  apply tendsto_nhds_unique h₁
  convert h₂ using 1
  funext n
  simp_rw [geometricPartial_eq_sum, Complex.ofReal_sum, Finset.sum_mul, fourierMassFeature_apply,
    inner_fourierMassDegree hb hs]
  rfl

set_option maxHeartbeats 2100000 in
/-- The feature is continuous in the norm of the Hilbert sum on the disk. -/
theorem continuous_fourierMassFeature (hb : Bornology.IsBounded (Ω : Set Point)) {s : ℝ} (hs : 0 < s) :
    Continuous (fourierMassFeature hb hs) := by
  let D := (lowFrequencies s : Set Point)
  let m := fourierMassFeature hb hs
  let k : D → Point := fun η => angularFrequency η
  have hc : Continuous (fun _ : Point => (2 * Real.pi : ℝ)) := continuous_const
  have hk : Continuous k := (show Continuous angularFrequency from hc.smul continuous_id).comp continuous_subtype_val
  have he : Continuous (fun η : D => H1.value Ω (planeWaveH1 hb (k η))) :=
    (continuous_value_planeWaveH1 hb).comp hk
  have hden : Continuous (fun p : D × D => s - ⟪k p.1, k p.2⟫_ℝ) :=
    continuous_const.sub ((hk.comp continuous_fst).inner (hk.comp continuous_snd))
  have hgeom : Continuous (fun p : D × D => geometricKernel s (k p.1) (k p.2)) :=
    Complex.continuous_ofReal.comp (hden.inv₀ fun p =>
      (sub_pos.mpr ((le_abs_self _).trans_lt (abs_inner_lt_of_mem_frequencyDisk p.1.property p.2.property))).ne')
  have hinner : Continuous (fun p : D × D => ⟪m p.1, m p.2⟫_ℂ) := by
    simp_rw [show ∀ (x y : D), ⟪m x, m y⟫_ℂ =
        geometricKernel s (k x) (k y) * ⟪H1.value Ω (planeWaveH1 hb (k x)), H1.value Ω (planeWaveH1 hb (k y))⟫_ℂ
      from inner_fourierMassFeature hb hs]
    exact hgeom.mul ((he.comp continuous_fst).inner (he.comp continuous_snd))
  exact continuous_of_continuous_inner_pairs hinner

end PlanarEigenvalueComparison
