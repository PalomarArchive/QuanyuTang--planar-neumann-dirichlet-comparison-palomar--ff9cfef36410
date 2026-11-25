module

public import PlanarEigenvalueComparison.Sobolev
import Mathlib.Tactic.Ring

/-! # Weak integration by parts against the Dirichlet form domain -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

theorem H1.ofTest_add (φ ψ : 𝓓(Ω, ℂ)) : H1.ofTest (φ + ψ) = H1.ofTest φ + H1.ofTest ψ := by
  apply H1.value_injective Ω
  rw [map_add, H1.value_ofTest, H1.value_ofTest, H1.value_ofTest]
  apply Lp.ext
  filter_upwards [(test_memLp (φ + ψ)).coeFn_toLp, (test_memLp φ).coeFn_toLp,
    (test_memLp ψ).coeFn_toLp, Lp.coeFn_add ((test_memLp φ).toLp _) ((test_memLp ψ).toLp _)]
      with x hsum hφ hψ hadd
  rw [hsum, hadd, Pi.add_apply, hφ, hψ]
  rfl

theorem H1.ofTest_smul (c : ℂ) (φ : 𝓓(Ω, ℂ)) : H1.ofTest (c • φ) = c • H1.ofTest φ := by
  apply H1.value_injective Ω
  rw [map_smul, H1.value_ofTest, H1.value_ofTest]
  apply Lp.ext
  filter_upwards [(test_memLp (c • φ)).coeFn_toLp, (test_memLp φ).coeFn_toLp,
    Lp.coeFn_smul c ((test_memLp φ).toLp _)] with x hprod hφ hsmul
  rw [hprod, hsmul, Pi.smul_apply, hφ]
  rfl

theorem testPartial_complexTest (φ : 𝓓(Ω, ℝ)) (i : Fin 2) (x : Point) :
    testPartial i (complexTest φ) x = (testPartial i φ x : ℂ) := by
  have hfun : (complexTest φ : Point → ℂ) = Complex.ofRealCLM ∘ φ := by
    simp [complexTest, TestFunction.postcompCLM_apply]
  have hder := (Complex.ofRealCLM.hasFDerivAt.comp x
    ((φ.contDiff.differentiable (by simp)) x).hasFDerivAt).fderiv
  rw [testPartial_apply, hfun, hder, testPartial_apply]
  rfl

theorem gradient_of_complexTest (φ : 𝓓(Ω, ℝ)) (i : Fin 2) :
    H1.gradient Ω (H1.ofTest (complexTest φ)) i = realTestValue (testPartial i φ) := by
  apply Lp.ext
  filter_upwards [(testPartial_memLp (complexTest φ) i).coeFn_toLp,
    (realTest_memLp (testPartial i φ)).coeFn_toLp] with x h₁ h₂
  change (testPartial_memLp (complexTest φ) i).toLp _ x =
    (realTest_memLp (testPartial i φ)).toLp _ x
  rw [h₁, h₂, ← testPartial_apply, testPartial_complexTest]

set_option maxHeartbeats 500000 in
/-- The defining weak derivative identity with a complex test function. -/
theorem weak_gradient_pairing_test (φ : 𝓓(Ω, ℂ)) (u : H1 Ω) (i : Fin 2) :
    ⟪H1.gradient Ω (H1.ofTest φ) i, H1.value Ω u⟫_ℂ =
      -⟪H1.value Ω (H1.ofTest φ), H1.gradient Ω u i⟫_ℂ := by
  have hReal (ψ : 𝓓(Ω, ℝ)) :
      ⟪H1.gradient Ω (H1.ofTest (complexTest ψ)) i, H1.value Ω u⟫_ℂ =
        -⟪H1.value Ω (H1.ofTest (complexTest ψ)), H1.gradient Ω u i⟫_ℂ := by
    rw [gradient_of_complexTest, value_of_complexTest]
    exact u.property i ψ
  let φr : 𝓓(Ω, ℝ) := TestFunction.postcompCLM Complex.reCLM φ
  let φi : 𝓓(Ω, ℝ) := TestFunction.postcompCLM Complex.imCLM φ
  have hφ : φ = complexTest φr + Complex.I • complexTest φi := by
    ext x
    simpa [φr, φi, complexTest, TestFunction.postcompCLM_apply, smul_eq_mul, mul_comm] using
      (Complex.re_add_im (φ x)).symm
  rw [hφ, H1.ofTest_add, H1.ofTest_smul]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, inner_add_left, inner_smul_left, hReal]
  ring

set_option maxHeartbeats 650000 in
/-- Weak integration by parts with one argument in `H¹₀(Ω)`. -/
theorem weak_gradient_pairing_H10 {v : H1 Ω} (hv : v ∈ H10 Ω) (u : H1 Ω) (i : Fin 2) :
    ⟪H1.gradient Ω v i, H1.value Ω u⟫_ℂ = -⟪H1.value Ω v, H1.gradient Ω u i⟫_ℂ := by
  let S : Set (H1 Ω) := {v | ⟪H1.gradient Ω v i, H1.value Ω u⟫_ℂ =
    -⟪H1.value Ω v, H1.gradient Ω u i⟫_ℂ}
  have hgrad : Continuous (fun w : H1 Ω => H1.gradient Ω w i) :=
    ((PiLp.proj 2 _ i : GradientL2 Ω →L[ℂ] L2 Ω).continuous).comp (H1.gradient Ω).continuous
  have hclosed : IsClosed S :=
    isClosed_eq (hgrad.inner continuous_const) ((H1.value Ω).continuous.inner continuous_const).neg
  have hspan : (Submodule.span ℂ (Set.range (H1.ofTest (Ω := Ω))) : Set (H1 Ω)) ⊆ S := by
    intro w hw
    refine Submodule.span_induction (p := fun w _ => w ∈ S) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨φ, rfl⟩
      exact weak_gradient_pairing_test φ u i
    · simp [S]
    · intro a b _ _ ha hb
      change ⟪H1.gradient Ω a i, H1.value Ω u⟫_ℂ = -⟪H1.value Ω a, H1.gradient Ω u i⟫_ℂ at ha
      change ⟪H1.gradient Ω b i, H1.value Ω u⟫_ℂ = -⟪H1.value Ω b, H1.gradient Ω u i⟫_ℂ at hb
      simp only [S, Set.mem_ofPred_eq, map_add, PiLp.add_apply, inner_add_left, ha, hb, neg_add]
    · intro c a _ ha
      change ⟪H1.gradient Ω a i, H1.value Ω u⟫_ℂ = -⟪H1.value Ω a, H1.gradient Ω u i⟫_ℂ at ha
      simp only [S, Set.mem_ofPred_eq, map_smul, PiLp.smul_apply, inner_smul_left, ha, mul_neg]
  exact closure_minimal hspan hclosed hv

end PlanarEigenvalueComparison
