module

public import PlanarEigenvalueComparison.ComponentWaveLift
public import PlanarEigenvalueComparison.DomainDecomposition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Boundary pairings and the energy outside the original domain -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 6

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Topology

namespace PlanarEigenvalueComparison

variable {Ω M V : Opens Point}
variable [Fintype (exteriorComponents (Ω : Set Point))]

theorem gradient_componentWaveLiftH1_of_exterior (χ : ComponentCutoffs (Ω : Set Point))
    (outer : exteriorComponents (Ω : Set Point))
    (hCb : ∀ C : exteriorComponents (Ω : Set Point), C ≠ outer → Bornology.IsBounded (C : Set Point))
    (c : exteriorComponents (Ω : Set Point) → ℂ) (K : Point)
    (hb : Bornology.IsBounded (M : Set Point)) (i : Fin 2)
    (hV : V ≤ M) (hVe : (V : Set Point) ⊆ exterior (Ω : Set Point)) :
    H1.gradient V (restrictH1 hV (componentWaveLiftH1 χ outer c K hb)) i =
      (Complex.I * (K i : ℂ)) • H1.value V (restrictH1 hV (componentWaveLiftH1 χ outer c K hb)) := by
  rw [gradient_restrictH1, value_restrictH1]
  apply Lp.ext
  filter_upwards [restrictL2_ae hV (H1.gradient M (componentWaveLiftH1 χ outer c K hb) i),
    restrictL2_ae hV (H1.value M (componentWaveLiftH1 χ outer c K hb)),
    Lp.coeFn_smul (Complex.I * (K i : ℂ)) (restrictL2 hV (H1.value M (componentWaveLiftH1 χ outer c K hb))),
    ae_restrict_of_ae_restrict_of_subset hV
      (gradient_smoothOnBoundedH1_ae hb (contDiff_componentWaveLift χ outer c K) i),
    ae_restrict_of_ae_restrict_of_subset hV
      (value_smoothOnBoundedH1_ae hb (contDiff_componentWaveLift χ outer c K)),
    ae_restrict_mem V.isOpen.measurableSet] with x h₁ h₂ h₃ h₄ h₅ hx
  rw [h₁, h₃, Pi.smul_apply, h₂]
  unfold componentWaveLiftH1
  rw [h₄, h₅]
  let C : exteriorComponents (Ω : Set Point) :=
    ⟨connectedComponentIn (exterior (Ω : Set Point)) x, ⟨x, hVe hx, rfl⟩⟩
  have hxC : x ∈ (C : Set Point) := mem_connectedComponentIn (hVe hx)
  have hopen : IsOpen (C : Set Point) := (isOpen_exterior (Ω : Set Point)).connectedComponentIn
  have hN : ∀ᶠ y in 𝓝 x, y ∈ (C : Set Point) := hopen.mem_nhds hxC
  have he : componentWaveLift χ outer c K =ᶠ[𝓝 x] fun y => c C * planeWave K y :=
    hN.mono fun y hy => componentWaveLift_eq_on_component χ outer C hCb c K hy
  have hderiv : fderiv ℝ (fun y => c C * planeWave K y) x = c C • fderiv ℝ (planeWave K) x :=
    fderiv_const_smul ((contDiff_planeWave K).differentiable (by simp) x) (c C)
  rw [he.fderiv_eq, hderiv]
  rw [he.self_of_nhds]
  simp only [smul_apply, smul_eq_mul, fderiv_planeWave_coordinate]
  ring

set_option maxHeartbeats 1200000 in
theorem boundaryCoordinateForm_of_planeGradients {K L : Point} {u v : H1 M} (i : Fin 2)
    (hu : H1.gradient M u i = (Complex.I * (K i : ℂ)) • H1.value M u)
    (hv : H1.gradient M v i = (Complex.I * (L i : ℂ)) • H1.value M v) :
    boundaryCoordinateForm M i u v = Complex.I * ((L i : ℂ) - (K i : ℂ)) * mass M u v := by
  rw [boundaryCoordinateForm_apply, hu, hv, inner_smul_left, inner_smul_right, mass_apply]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem helmholtzForm_of_planeGradients (s : ℝ) {K L : Point} {u v : H1 M}
    (hu : ∀ i, H1.gradient M u i = (Complex.I * (K i : ℂ)) • H1.value M u)
    (hv : ∀ i, H1.gradient M v i = (Complex.I * (L i : ℂ)) • H1.value M v) :
    helmholtzForm M s u v = ((⟪K, L⟫_ℝ - s : ℝ) : ℂ) * mass M u v := by
  change energy M u v - (s : ℂ) * mass M u v = _
  simp only [energy_apply, PiLp.inner_apply, hu, hv, inner_smul_left, inner_smul_right,
    mass_apply, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]
  simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Complex.ofReal_add, Complex.ofReal_mul]
  have hI := Complex.I_mul_I
  linear_combination (-(K 0 : ℂ) * (L 0 : ℂ) - (K 1 : ℂ) * (L 1 : ℂ)) *
    ⟪H1.value M u, H1.value M v⟫_ℂ * hI

variable (χ : ComponentCutoffs (Ω : Set Point)) (outer : exteriorComponents (Ω : Set Point))
variable (hb : Bornology.IsBounded (M : Set Point))

/-- The exterior portions of the smooth lifts, restricted to the ambient volume. -/
def exteriorComponentWave (c : exteriorComponents (Ω : Set Point) → ℂ) (K : Point) : H1 (exteriorWithin Ω M) :=
  restrictH1 (exteriorWithin_le Ω M) (componentWaveLiftH1 χ outer c K hb)

/-- The total overlap of the wave boundary data, with the exterior volume subtracted. -/
def componentWaveOverlap (c d : exteriorComponents (Ω : Set Point) → ℂ) (K L : Point) : ℂ :=
  star (c outer) * d outer * mass M (planeWaveH1 hb K) (planeWaveH1 hb L) -
    mass (exteriorWithin Ω M) (exteriorComponentWave χ outer hb c K) (exteriorComponentWave χ outer hb d L)

theorem exteriorComponentWave_gradient
    (hCb : ∀ C : exteriorComponents (Ω : Set Point), C ≠ outer → Bornology.IsBounded (C : Set Point))
    (c : exteriorComponents (Ω : Set Point) → ℂ) (K : Point) (i : Fin 2) :
    H1.gradient (exteriorWithin Ω M) (exteriorComponentWave χ outer hb c K) i =
      (Complex.I * (K i : ℂ)) • H1.value (exteriorWithin Ω M) (exteriorComponentWave χ outer hb c K) :=
  gradient_componentWaveLiftH1_of_exterior χ outer hCb c K hb i (exteriorWithin_le Ω M) inf_le_right

set_option maxHeartbeats 1500000 in
theorem boundaryCoordinateForm_componentWaveLift (hΩ : IsAdmissible Ω) (hΩM : Ω ≤ M)
    (hinside : exterior (outer : Set Point) ⊆ (M : Set Point))
    (hCb : ∀ C : exteriorComponents (Ω : Set Point), C ≠ outer → Bornology.IsBounded (C : Set Point))
    (c d : exteriorComponents (Ω : Set Point) → ℂ) (K L : Point) (i : Fin 2)
    {u v : H1 Ω} (hu : u - componentWaveLiftH1 χ outer c K hΩ.2.2.1 ∈ H10 Ω)
    (hv : v - componentWaveLiftH1 χ outer d L hΩ.2.2.1 ∈ H10 Ω) :
    boundaryCoordinateForm Ω i u v = Complex.I * ((L i : ℂ) - (K i : ℂ)) *
      componentWaveOverlap χ outer hb c d K L := by
  let f := componentWaveLiftH1 χ outer c K hb
  let g := componentWaveLiftH1 χ outer d L hb
  let E := exteriorComponentWave χ outer hb c K
  let F := exteriorComponentWave χ outer hb d L
  have hsplit := boundaryCoordinateForm_decomposition hΩM hΩ.2.2.1 hΩ.2.2.2 i f g
  have hfe : restrictH1 hΩM f = componentWaveLiftH1 χ outer c K hΩ.2.2.1 :=
    restrictH1_componentWaveLiftH1 hΩM χ outer c K hb hΩ.2.2.1
  have hge : restrictH1 hΩM g = componentWaveLiftH1 χ outer d L hΩ.2.2.1 :=
    restrictH1_componentWaveLiftH1 hΩM χ outer d L hb hΩ.2.2.1
  rw [hfe, hge, ← boundaryCoordinateForm_congr_left i hu, ← boundaryCoordinateForm_congr_right i hv] at hsplit
  change boundaryCoordinateForm M i f g = boundaryCoordinateForm Ω i u v + boundaryCoordinateForm _ i E F at hsplit
  rw [boundaryCoordinateForm_congr_left i (componentWaveLiftH1_sub_outer_mem_H10 χ outer c K hb hinside),
    boundaryCoordinateForm_congr_right i (componentWaveLiftH1_sub_outer_mem_H10 χ outer d L hb hinside)] at hsplit
  have hE := boundaryCoordinateForm_of_planeGradients i
    (exteriorComponentWave_gradient χ outer hb hCb c K i) (exteriorComponentWave_gradient χ outer hb hCb d L i)
  have hM := boundaryCoordinateForm_of_planeGradients i (gradient_planeWaveH1 hb K i) (gradient_planeWaveH1 hb L i)
  have hEF : boundaryCoordinateForm (exteriorWithin Ω M) i E F =
      Complex.I * ((L i : ℂ) - (K i : ℂ)) * mass _ E F := hE
  simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul, hM, hEF] at hsplit
  unfold componentWaveOverlap
  change _ = Complex.I * ((L i : ℂ) - (K i : ℂ)) *
    ((starRingEnd ℂ) (c outer) * d outer * mass M (planeWaveH1 hb K) (planeWaveH1 hb L) - mass _ E F)
  linear_combination -hsplit

end PlanarEigenvalueComparison
