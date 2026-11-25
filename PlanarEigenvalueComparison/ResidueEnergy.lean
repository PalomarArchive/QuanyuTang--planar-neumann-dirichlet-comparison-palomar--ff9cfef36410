module

public import PlanarEigenvalueComparison.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Differentiating energies of scaled Helmholtz families at resonance -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Filter Set TopologicalSpace
open scoped InnerProductSpace Topology

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point} {s₀ : ℝ}

private theorem hasDerivAt_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {r : E}
    (L : E →L[ℝ] F) (hf : HasDerivAt f r s₀) : HasDerivAt (L ∘ f) (L r) s₀ :=
  L.hasFDerivAt.comp_hasDerivAt s₀ hf

theorem helmholtzForm_apply (s : ℝ) (u v : H1 Ω) :
    helmholtzForm Ω s u v = energy Ω u v - (s : ℂ) * mass Ω u v := rfl

set_option maxHeartbeats 1400000 in
theorem hasDerivAt_helmholtzForm {u v : ℝ → H1 Ω} {u' v' : H1 Ω}
    (hu : HasDerivAt u u' s₀) (hv : HasDerivAt v v' s₀) :
    HasDerivAt (fun s => helmholtzForm Ω s (u s) (v s))
      (helmholtzForm Ω s₀ (u s₀) v' + helmholtzForm Ω s₀ u' (v s₀) - mass Ω (u s₀) (v s₀)) s₀ := by
  let j := (H1.value Ω).restrictScalars ℝ
  let D := (H1.gradient Ω).restrictScalars ℝ
  have he : HasDerivAt (fun s => energy Ω (u s) (v s))
      (energy Ω (u s₀) v' + energy Ω u' (v s₀)) s₀ :=
    HasDerivAt.inner ℂ (hasDerivAt_clm D hu) (hasDerivAt_clm D hv)
  have hm : HasDerivAt (fun s => mass Ω (u s) (v s)) (mass Ω (u s₀) v' + mass Ω u' (v s₀)) s₀ :=
    HasDerivAt.inner ℂ (hasDerivAt_clm j hu) (hasDerivAt_clm j hv)
  have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s₀ := by simpa using (hasDerivAt_id s₀).ofReal_comp
  simp only [helmholtzForm_apply]
  convert he.sub (hs.mul hm) using 1
  ring

private theorem weak_helmholtz_scaled_derivative {u : ℝ → H1 Ω} {u' : H1 Ω}
    (hu : HasDerivAt u u' s₀) (hw : ∀ᶠ s in 𝓝 s₀, u s ∈ helmholtzSolutions Ω s)
    {d : H1 Ω} (hd : d ∈ H10 Ω) : helmholtzForm Ω s₀ d u' = mass Ω d (u s₀) := by
  have hD := hasDerivAt_helmholtzForm (hasDerivAt_const s₀ d) hu
  have he : (fun s => helmholtzForm Ω s d (u s)) =ᶠ[𝓝 s₀] fun _ => (0 : ℂ) :=
    hw.mono fun s hs => hs d hd
  have hzero := (hasDerivAt_const s₀ (0 : ℂ)).congr_of_eventuallyEq he
  have h := hD.unique hzero
  simpa only [map_zero, LinearMap.zero_apply, add_zero, sub_eq_zero] using h

set_option maxHeartbeats 1700000 in
/-- The derivative of the scaled energy is the difference between the
Dirichlet and Neumann masses of its residue. -/
theorem hasDerivAt_energy_of_resonant_residue {u : ℝ → H1 Ω} {u' d n : H1 Ω}
    (hu : HasDerivAt u u' s₀) (hw : ∀ᶠ s in 𝓝 s₀, u s ∈ helmholtzSolutions Ω s)
    (hres : u s₀ = d + n) (hd : d ∈ dirichletEigenspace Ω s₀) (hn : n ∈ neumannEigenspace Ω s₀) :
    HasDerivAt (fun s => helmholtzForm Ω s (u s) (u s)) (mass Ω d d - mass Ω n n) s₀ := by
  let q := helmholtzForm Ω s₀
  let m := mass Ω
  have hqD : q d u' = m d (d + n) := (weak_helmholtz_scaled_derivative hu hw hd.1).trans
    (congrArg (mass Ω d) hres)
  have hqN (v : H1 Ω) : q v n = 0 := hn.2 v Submodule.mem_top
  have hqN' (v : H1 Ω) : q n v = 0 := (helmholtzForm_isSymm Ω s₀).eq_iff.mp (hqN v)
  have hqDSwap : q u' d = m (d + n) d := by
    calc
      _ = (starRingEnd ℂ) (q d u') := ((helmholtzForm_isSymm Ω s₀).eq d u').symm
      _ = (starRingEnd ℂ) (m d (d + n)) := congrArg (starRingEnd ℂ) hqD
      _ = _ := inner_conj_symm (H1.value Ω (d + n)) (H1.value Ω d)
  have he : q (u s₀) u' + q u' (u s₀) - m (u s₀) (u s₀) = m d d - m n n := by
    rw [hres]
    simp only [map_add, LinearMap.add_apply, hqN', hqN, add_zero, hqD, hqDSwap]
    ring
  exact he ▸ hasDerivAt_helmholtzForm hu hu

/-- Differentiation with respect to positive wave number introduces the
energy derivative `2 * κ` in the residue formula. -/
theorem hasDerivAt_energy_of_resonant_residue_waveNumber {κ : ℝ} (hκ : 0 < κ) {u : ℝ → H1 Ω} {d n : H1 Ω}
    (hu : DifferentiableAt ℝ u κ) (hw : ∀ᶠ t : ℝ in 𝓝 κ, u t ∈ helmholtzSolutions Ω (t ^ 2))
    (hres : u κ = d + n) (hd : d ∈ dirichletEigenspace Ω (κ ^ 2)) (hn : n ∈ neumannEigenspace Ω (κ ^ 2)) :
    HasDerivAt (fun t => helmholtzForm Ω (t ^ 2) (u t) (u t))
      ((2 * κ : ℝ) • (mass Ω d d - mass Ω n n)) κ := by
  let v := u ∘ Real.sqrt
  have hκ2 : 0 < κ ^ 2 := pow_pos hκ _
  have hs := Real.hasDerivAt_sqrt hκ2.ne'
  have hs0 : Real.sqrt (κ ^ 2) = κ := Real.sqrt_sq hκ.le
  have hu' : DifferentiableAt ℝ u (Real.sqrt (κ ^ 2)) := hs0.symm ▸ hu
  have hv : DifferentiableAt ℝ v (κ ^ 2) := hu'.comp (κ ^ 2) hs.differentiableAt
  have hV : ∀ᶠ s : ℝ in 𝓝 (κ ^ 2), v s ∈ helmholtzSolutions Ω s := by
    have hh : ∀ᶠ s : ℝ in 𝓝 (κ ^ 2), u (Real.sqrt s) ∈ helmholtzSolutions Ω ((Real.sqrt s) ^ 2) :=
      Real.continuous_sqrt.continuousAt (hs0.symm ▸ hw)
    filter_upwards [hh, (isOpen_Ioi.mem_nhds hκ2 : Ioi 0 ∈ 𝓝 (κ ^ 2))] with s h hs'
    rwa [Real.sq_sqrt (le_of_lt hs')] at h
  have hv0 : v (κ ^ 2) = d + n := by change u (Real.sqrt (κ ^ 2)) = _; rwa [hs0]
  have he := hasDerivAt_energy_of_resonant_residue hv.hasDerivAt hV hv0 hd hn
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * κ) κ := by simpa using hasDerivAt_pow 2 κ
  apply (HasDerivAt.scomp (h := fun t : ℝ => t ^ 2) κ he hpow).congr_of_eventuallyEq
  filter_upwards [(isOpen_Ioi.mem_nhds hκ : Ioi 0 ∈ 𝓝 κ)] with t ht
  change helmholtzForm Ω (t ^ 2) (u t) (u t) = helmholtzForm Ω (t ^ 2) (u (Real.sqrt (t ^ 2))) (u (Real.sqrt (t ^ 2)))
  rw [Real.sqrt_sq (le_of_lt ht)]

end PlanarEigenvalueComparison
