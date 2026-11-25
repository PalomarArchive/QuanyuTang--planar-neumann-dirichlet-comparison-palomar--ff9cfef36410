module

public import PlanarEigenvalueComparison.FirstOrderSystem
public import PlanarEigenvalueComparison.PlaneWaveTrace
public import PlanarEigenvalueComparison.PoleRemoval
import PlanarEigenvalueComparison.BoundaryAlgebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Polarized Helmholtz energy of first-order conjugates -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5
set_option maxHeartbeats 1500000

open TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

theorem FirstOrderPair.green_right_of_planeTrace {κ : ℝ} {h g : H1 Ω} {K : Point}
    (hp : FirstOrderPair κ h g) (ht : HasPlaneWaveTangentialTrace h K) (u : H1 Ω) :
    helmholtzForm Ω (κ ^ 2) u g = (Complex.I * (κ : ℂ)) * boundaryCoordinateForm Ω 0 u g +
      ((κ : ℂ) + (K 0 : ℂ)) * boundaryCoordinateForm Ω 1 u h - (K 1 : ℂ) * boundaryCoordinateForm Ω 0 u h := by
  rw [hp.green_right, ht.right]
  linear_combination ((K 1 : ℂ) * boundaryCoordinateForm Ω 0 u h -
    (K 0 : ℂ) * boundaryCoordinateForm Ω 1 u h) * Complex.I_mul_I

theorem FirstOrderPair.green_left_of_test_planeTrace {κ : ℝ} {h g u : H1 Ω} {K : Point}
    (hp : FirstOrderPair κ h g) (ht : HasPlaneWaveTangentialTrace u K) :
    helmholtzForm Ω (κ ^ 2) u h = -((κ : ℂ) - (K 0 : ℂ)) * boundaryCoordinateForm Ω 1 u g -
      (K 1 : ℂ) * boundaryCoordinateForm Ω 0 u g - (Complex.I * (κ : ℂ)) * boundaryCoordinateForm Ω 0 u h := by
  rw [hp.green_left, ht g]
  linear_combination ((K 1 : ℂ) * boundaryCoordinateForm Ω 0 u g -
    (K 0 : ℂ) * boundaryCoordinateForm Ω 1 u g) * Complex.I_mul_I

/-- The combination of the two solutions entering the polarized identity. -/
def combinedConjugate (κ : ℝ) (K : Point) (h g : H1 Ω) : H1 Ω :=
  ((κ - K 0 : ℝ) : ℂ) • g + (Complex.I * (K 1 : ℂ)) • h

theorem combinedConjugate_mem_helmholtzSolutions {κ : ℝ} {h g : H1 Ω} (hp : FirstOrderPair κ h g) (K : Point) :
    combinedConjugate κ K h g ∈ helmholtzSolutions Ω (κ ^ 2) :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ hp.mem_helmholtzSolutions.2)
    (Submodule.smul_mem _ _ hp.mem_helmholtzSolutions.1)

private theorem helmholtzForm_at_seed_right (hb : Bornology.IsBounded (Ω : Set Point)) (κ : ℝ) (u : H1 Ω) :
    helmholtzForm Ω (κ ^ 2) u (planeWaveH1 hb (seedFrequency κ)) =
      (Complex.I * (κ : ℂ)) * boundaryCoordinateForm Ω 0 u (planeWaveH1 hb (seedFrequency κ)) := by
  let e := planeWaveH1 hb (seedFrequency κ)
  have he₀ : H1.gradient Ω e 0 = (Complex.I * (κ : ℂ)) • H1.value Ω e := by
    simpa [e, seedFrequency, EuclideanSpace.single] using gradient_planeWaveH1 hb (seedFrequency κ) 0
  have he₁ : H1.gradient Ω e 1 = 0 := by
    simpa [e, seedFrequency, EuclideanSpace.single] using gradient_planeWaveH1 hb (seedFrequency κ) 1
  change energy Ω u e - (((κ ^ 2 : ℝ) : ℂ)) * mass Ω u e = _
  rw [energy_apply, PiLp.inner_apply, Fin.sum_univ_two, mass_apply, boundaryCoordinateForm_apply, he₀, he₁]
  simp only [inner_zero_right, add_zero, inner_smul_right, Complex.ofReal_pow]
  linear_combination -((κ : ℂ) ^ 2 * ⟪H1.value Ω u, H1.value Ω e⟫_ℂ) * Complex.I_mul_I

theorem helmholtzForm_at_seed_left (hb : Bornology.IsBounded (Ω : Set Point)) (κ : ℝ) (u : H1 Ω) :
    helmholtzForm Ω (κ ^ 2) (planeWaveH1 hb (seedFrequency κ)) u =
      -(Complex.I * (κ : ℂ)) * boundaryCoordinateForm Ω 0 (planeWaveH1 hb (seedFrequency κ)) u := by
  rw [← (helmholtzForm_isSymm Ω _).eq, helmholtzForm_at_seed_right]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, (boundaryCoordinateForm_isSymm _).eq, neg_mul]

set_option maxHeartbeats 1300000 in
/-- The combined conjugate is orthogonal to the seed when the coordinate
boundary pairings have the plane-wave overlap at that seed. -/
theorem FirstOrderPair.combinedConjugate_orthogonal_seed (hb : Bornology.IsBounded (Ω : Set Point))
    {κ : ℝ} {h g : H1 Ω} (hp : FirstOrderPair κ h g) (K : Point) (W : ℂ)
    (hDx : boundaryCoordinateForm Ω 0 (planeWaveH1 hb (seedFrequency κ)) h =
      Complex.I * ((K 0 : ℂ) - (κ : ℂ)) * W)
    (hDy : boundaryCoordinateForm Ω 1 (planeWaveH1 hb (seedFrequency κ)) h = Complex.I * (K 1 : ℂ) * W) :
    helmholtzForm Ω (κ ^ 2) (planeWaveH1 hb (seedFrequency κ)) (combinedConjugate κ K h g) = 0 := by
  let e := planeWaveH1 hb (seedFrequency κ)
  have hte := planeWaveH1_hasPlaneWaveTangentialTrace hb (seedFrequency κ) h
  have he : tangentialForm Ω e h = -(Complex.I * (κ : ℂ)) * boundaryCoordinateForm Ω 1 e h := by
    simpa [e, seedFrequency, EuclideanSpace.single] using hte
  have hg₁ := hp.green_right e
  rw [he] at hg₁
  have hg₂ : helmholtzForm Ω (κ ^ 2) e g = -(Complex.I * (κ : ℂ)) * boundaryCoordinateForm Ω 0 e g :=
    helmholtzForm_at_seed_left hb κ g
  have hg : helmholtzForm Ω (κ ^ 2) e g = (κ : ℂ) * boundaryCoordinateForm Ω 1 e h := by
    linear_combination (hg₁ + hg₂) / 2 -
      ((κ : ℂ) * boundaryCoordinateForm Ω 1 e h / 2) * Complex.I_mul_I
  have hh : helmholtzForm Ω (κ ^ 2) e h = -(Complex.I * (κ : ℂ)) * boundaryCoordinateForm Ω 0 e h :=
    helmholtzForm_at_seed_left hb κ h
  change helmholtzForm Ω (κ ^ 2) e (combinedConjugate κ K h g) = 0
  rw [combinedConjugate, map_add, map_smul, map_smul]
  simp only [smul_eq_mul, hg, hh, show boundaryCoordinateForm Ω 0 e h = _ from hDx,
    show boundaryCoordinateForm Ω 1 e h = _ from hDy, Complex.ofReal_sub]
  linear_combination (-((K 0 : ℂ) - κ) * (κ : ℂ) * (K 1 : ℂ) * W * Complex.I) * Complex.I_mul_I

set_option maxHeartbeats 2100000 in
/-- The polarized energy identity from the first-order equations and the
coordinate pairings of the boundary wave traces. -/
theorem polarized_conjugate_energy {κ : ℝ} {hK gK hL gL : H1 Ω} (K L : Point) (W : ℂ)
    (hpK : FirstOrderPair κ hK gK) (hpL : FirstOrderPair κ hL gL)
    (htK : HasPlaneWaveTangentialTrace hK K) (htL : HasPlaneWaveTangentialTrace hL L)
    (hDx : boundaryCoordinateForm Ω 0 hK hL = Complex.I * ((L 0 : ℂ) - (K 0 : ℂ)) * W)
    (hDy : boundaryCoordinateForm Ω 1 hK hL = Complex.I * ((L 1 : ℂ) - (K 1 : ℂ)) * W) :
    let z := ⟪K, L⟫_ℝ
    let dK := ‖K‖ ^ 2 - κ ^ 2
    let dL := ‖L‖ ^ 2 - κ ^ 2
    helmholtzForm Ω (κ ^ 2) (combinedConjugate κ K hK gK) (combinedConjugate κ L hL gL) =
      ((z - κ ^ 2 : ℝ) : ℂ) * helmholtzForm Ω (κ ^ 2) hK hL +
        ((dK * dL - (z - κ ^ 2) ^ 2 : ℝ) : ℂ) * W := by
  let q := helmholtzForm Ω (κ ^ 2)
  let b := boundaryCoordinateForm Ω
  let p : ℂ := K 0
  let t : ℂ := K 1
  let r : ℂ := L 0
  let v : ℂ := L 1
  let c : ℂ := κ
  let Q := q hK hL
  let Ux := b 0 hK gL
  let Uy := b 1 hK gL
  let Vx := b 0 gK hL
  let Vy := b 1 gK hL
  let Dx := b 0 hK hL
  let Dy := b 1 hK hL
  have hq (x y : H1 Ω) : (starRingEnd ℂ) (q x y) = q y x := (helmholtzForm_isSymm Ω _).eq x y
  have h₁ : Q = -(c - p) * Uy - t * Ux - Complex.I * c * Dx := hpL.green_left_of_test_planeTrace htK
  have h₂ : Q = -(c - r) * Vy - v * Vx + Complex.I * c * Dx := by
    have hh := congrArg (starRingEnd ℂ) (hpK.green_left_of_test_planeTrace htL)
    change (starRingEnd ℂ) (q hL hK) = _ at hh
    simp only [map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, hq,
      (boundaryCoordinateForm_isSymm (Ω := Ω) _).eq] at hh
    change Q = -(c - r) * Vy - v * Vx - -Complex.I * c * Dx at hh
    linear_combination hh
  have h₃ : q hK gL = Complex.I * c * Ux + (c + r) * Dy - v * Dx := hpL.green_right_of_planeTrace htL hK
  have h₄ : q gK hL = -Complex.I * c * Vx + (c + p) * Dy - t * Dx := by
    have hh := congrArg (starRingEnd ℂ) (hpK.green_right_of_planeTrace htK hL)
    change (starRingEnd ℂ) (q hL gK) = _ at hh
    simp only [map_sub, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, hq,
      (boundaryCoordinateForm_isSymm (Ω := Ω) _).eq] at hh
    exact hh
  have h₅ : q gK gL = Complex.I * c * b 0 gK gL + (c + r) * Vy - v * Vx :=
    hpL.green_right_of_planeTrace htL gK
  have h₆ : q gK gL = -Complex.I * c * b 0 gK gL + (c + p) * Uy - t * Ux := by
    have hh := congrArg (starRingEnd ℂ) (hpK.green_right_of_planeTrace htK gL)
    change (starRingEnd ℂ) (q gL gK) = _ at hh
    simp only [map_sub, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, hq,
      (boundaryCoordinateForm_isSymm (Ω := Ω) _).eq] at hh
    exact hh
  have h₇ : q gK gL = Q + c * (Uy + Vy) := by linear_combination (h₅ + h₆ - h₁ - h₂) / 2
  have hU : (c - p) * Uy + t * Ux = -Q - Complex.I * c * Dx := by linear_combination h₁
  have hV : (c - r) * Vy + v * Vx = -Q + Complex.I * c * Dx := by linear_combination h₂
  have hAlg := polarized_boundary_algebra c p t r v Q W Ux Uy Vx Vy Dx Dy hU hV hDx hDy
  have hinner : (⟪K, L⟫_ℝ : ℂ) = p * r + t * v := by
    simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul,
      p, r, t, v, mul_comm]
  have hnorm (P : Point) : ((‖P‖ ^ 2 : ℝ) : ℂ) = (P 0 : ℂ) ^ 2 + (P 1 : ℂ) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_pow]
  dsimp only
  change q (combinedConjugate κ K hK gK) (combinedConjugate κ L hL gL) = _
  simp only [combinedConjugate, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_mul,
    hinner, hnorm, map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul,
    smul_eq_mul, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, h₃, h₄, h₇]
  change _ = (p * r + t * v - c ^ 2) * Q + ((p ^ 2 + t ^ 2 - c ^ 2) *
    (r ^ 2 + v ^ 2 - c ^ 2) - (p * r + t * v - c ^ 2) ^ 2) * W
  linear_combination hAlg - (t * v * Q) * Complex.I_mul_I

end PlanarEigenvalueComparison
