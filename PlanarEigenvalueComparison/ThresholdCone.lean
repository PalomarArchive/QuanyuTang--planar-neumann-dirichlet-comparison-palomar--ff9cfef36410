module

public import PlanarEigenvalueComparison.OuterSeed
public import PlanarEigenvalueComparison.ResonantIndex
public import PlanarEigenvalueComparison.BoundaryWaveEnergy
import Mathlib.Tactic.Abel

/-! # The nonnegative cone and its nullspace at index one -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Set TopologicalSpace
open scoped InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

/-- The seed wave is chosen on the energy circle and has an outer trace
outside the traces of the Neumann eigenspace. -/
structure ThresholdSeed (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point))
    (outer : exteriorComponents (Ω : Set Point)) (s : ℝ) where
  K : Point
  onSphere : ‖K‖ ^ 2 = s
  traceOutside : componentTrace χ outer (planeWaveH1 hΩ.2.2.1 K) ∉
    (neumannEigenspace Ω s).map (componentTrace χ outer)

/-- The Helmholtz vectors orthogonal to the seed. -/
@[expose]
def seedComplement (hΩ : IsAdmissible Ω) {s : ℝ} (K : Point) : Submodule ℂ (H1 Ω) :=
  helmholtzSolutions Ω s ⊓ ((helmholtzForm Ω s) (planeWaveH1 hΩ.2.2.1 K)).ker

set_option maxHeartbeats 2450000 in
theorem threshold_seedCone (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point))
    (outer : exteriorComponents (Ω : Set Point)) {s : ℝ} (hs : 0 ≤ s) (seed : ThresholdSeed hΩ χ outer s)
    (hindex : NegativeIndexAtMost (helmholtzForm Ω s) (helmholtzSolutions Ω s) 1) :
    NonnegativeOn (helmholtzForm Ω s) (seedComplement hΩ (s := s) seed.K) ∧
      ∀ x ∈ seedComplement hΩ (s := s) seed.K, helmholtzForm Ω s x x = 0 →
        ∃ (a : ℂ) (d : dirichletEigenspace Ω s) (n : neumannEigenspace Ω s),
          x = a • planeWaveH1 hΩ.2.2.1 seed.K + d.val + n.val := by
  let H := helmholtzSolutions Ω s
  let D := dirichletEigenspace Ω s
  let N := neumannEigenspace Ω s
  let q := helmholtzForm Ω s
  let Q := pullbackForm q H.subtype
  let e := planeWaveH1 hΩ.2.2.1 seed.K
  let E : H := ⟨e, planeWaveH1_mem_helmholtzSolutions hΩ.2.2.1 s seed.K seed.onSphere⟩
  have hQ : Q.IsSymm := ⟨fun x y => (helmholtzForm_isSymm Ω s).eq (x : H1 Ω) (y : H1 Ω)⟩
  have hI : NegativeIndexAtMost Q ⊤ 1 := by
    have h := negativeIndexAtMost_pullback_add (p := (0 : SesqForm H)) hindex H.subtype
      (by rw [Submodule.range_subtype]) (fun x _ => by simp)
    simpa only [add_zero] using h
  have hr (x : H) : x ∈ radical Q ↔ (x : H1 Ω) ∈ D ⊔ N := by
    rw [← (hasNegativeIndex_helmholtzSolutions hΩ hs).2]
    constructor
    · intro hx
      exact ⟨x.property, fun y hy => (mem_radical.mp hx) ⟨y, hy⟩⟩
    · intro hx
      exact mem_radical.mpr fun y => hx.2 _ y.property
  have he : E ∉ radical Q := by
    intro h
    obtain ⟨d, hd, n, hn, heq⟩ := Submodule.mem_sup.mp ((hr E).mp h)
    let T := componentTrace χ outer
    have htr : T d = 0 := componentTrace_of_mem_H10 χ outer hd.1
    have heq' := congrArg T heq
    change T (d + n) = T e at heq'
    rw [map_add, htr, zero_add] at heq'
    exact seed.traceOutside ⟨n, hn, heq'⟩
  have he₀ : Q E E = 0 := by
    change q e e = 0
    dsimp [q, e]
    rw [helmholtzForm_planeWaveH1, real_inner_self_eq_norm_sq, seed.onSphere, sub_self, Complex.ofReal_zero, zero_mul]
  have hnon := nonnegativeOn_ker_of_isotropic hQ hI he he₀
  refine ⟨?_, ?_⟩
  · intro x hx
    exact hnon ⟨x, hx.1⟩ hx.2
  · intro x hx hx₀
    let v : H := ⟨x, hx.1⟩
    obtain ⟨a, z, hz, hv⟩ := (null_iff_seed_add_radical hQ hI he he₀ (show Q E v = 0 from hx.2)).mp hx₀
    obtain ⟨d, hd, n, hn, heq⟩ := Submodule.mem_sup.mp ((hr z).mp hz)
    refine ⟨a, ⟨d, hd⟩, ⟨n, hn⟩, ?_⟩
    have hEq := congrArg (fun y : H => (y : H1 Ω)) hv
    change x = a • e + (z : H1 Ω) at hEq
    rw [hEq, ← heq]
    abel

set_option maxHeartbeats 1400000 in
theorem inner_of_dirichletEigenspace (s : ℝ) (d a : dirichletEigenspace Ω s) :
    ⟪d, a⟫_ℂ = ((s : ℂ) + 1) * mass Ω d.val a.val := by
  change ⟪(d : H1 Ω), (a : H1 Ω)⟫_ℂ = _
  rw [H1.inner_eq_mass_add_energy]
  have h : energy Ω d.val a.val = (s : ℂ) * mass Ω d.val a.val := sub_eq_zero.mp (a.property.2 d.val d.property.1)
  rw [h, add_mul, one_mul, add_comm]

end PlanarEigenvalueComparison
