module

public import PlanarEigenvalueComparison.PoleRemoval
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Analytic.Constructions

/-! # Analytic coefficients and denominator clearing for the period system -/

@[expose] public noncomputable section

open Filter Matrix Set
open scoped Matrix Topology

namespace PlanarEigenvalueComparison

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

theorem analyticAt_matrix_det {M : E → Matrix ι ι ℂ} {x : E}
    (hM : ∀ i j, AnalyticAt ℝ (fun y => M y i j) x) : AnalyticAt ℝ (fun y => (M y).det) x := by
  simp only [Matrix.det_apply']
  let g (σ : Equiv.Perm ι) (y : E) : ℂ := (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * ∏ i, M y (σ i) i
  have hg (σ : Equiv.Perm ι) : AnalyticAt ℝ (g σ) x := by
    let b (i : ι) (y : E) := M y (σ i) i
    have he : (∏ i, b i) = fun y => ∏ i, b i y := by funext y; rw [Finset.prod_apply]
    have hprod : AnalyticAt ℝ (fun y => ∏ i, b i y) x :=
      he ▸ Finset.analyticAt_prod (f := b) Finset.univ (fun i _ => hM (σ i) i)
    exact analyticAt_const.mul hprod
  have he : (∑ σ, g σ) = fun y => ∑ σ, g σ y := by funext y; rw [Finset.sum_apply]
  exact he ▸ Finset.analyticAt_sum (f := g) Finset.univ (fun σ _ => hg σ)

theorem analyticAt_matrix_cramer {M : E → Matrix ι ι ℂ} {f : E → ι → ℂ} {x : E}
    (hM : ∀ i j, AnalyticAt ℝ (fun y => M y i j) x) (hf : ∀ i, AnalyticAt ℝ (fun y => f y i) x)
    (i : ι) : AnalyticAt ℝ (fun y => (M y).cramer (f y) i) x := by
  simp only [Matrix.cramer_apply]
  apply analyticAt_matrix_det
  intro r c
  by_cases hc : c = i
  · subst c
    simpa only [Matrix.updateCol_self] using hf r
  · simpa only [Matrix.updateCol_ne hc] using hM r c

/-- The coefficient vector solving `A c + f = 0` when the determinant is nonzero. -/
def periodCoefficients (A : Matrix ι ι ℂ) (f : ι → ℂ) : ι → ℂ := -(A.det)⁻¹ • A.cramer f

theorem periodCoefficients_eq_zero (A : Matrix ι ι ℂ) (f : ι → ℂ) (hA : A.det ≠ 0) :
    A *ᵥ periodCoefficients A f + f = 0 := by
  rw [periodCoefficients, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, neg_mul,
    inv_mul_cancel₀ hA, neg_one_smul, neg_add_cancel]

theorem analyticAt_periodCoefficients {M : E → Matrix ι ι ℂ} {f : E → ι → ℂ} {x : E}
    (hM : ∀ i j, AnalyticAt ℝ (fun y => M y i j) x) (hf : ∀ i, AnalyticAt ℝ (fun y => f y i) x)
    (hdet : (M x).det ≠ 0) (i : ι) : AnalyticAt ℝ (fun y => periodCoefficients (M y) (f y) i) x := by
  simp only [periodCoefficients, Pi.smul_apply, smul_eq_mul]
  exact (((analyticAt_matrix_det hM).inv hdet).neg).mul (analyticAt_matrix_cramer hM hf i)

/-- The possible residue after solving the finite period problem. -/
def periodResidue (A : Matrix ι ι ℂ) (f : ι → ℂ) (C₀ : V) (C : ι → V) : V :=
  C₀ + ∑ j, periodCoefficients A f j • C j

private def clearedPeriodResidue (A : Matrix ι ι ℂ) (f : ι → ℂ) (C₀ : V) (C : ι → V) : V :=
  A.det • C₀ - ∑ j, A.cramer f j • C j

private theorem clearedPeriodResidue_eq (A : Matrix ι ι ℂ) (f : ι → ℂ) (C₀ : V) (C : ι → V)
    (hA : A.det ≠ 0) : clearedPeriodResidue A f C₀ C = A.det • periodResidue A f C₀ C := by
  simp only [clearedPeriodResidue, periodResidue, periodCoefficients, smul_add, Finset.smul_sum,
    Pi.smul_apply, smul_eq_mul, smul_smul, mul_neg, neg_mul]
  simp only [← mul_assoc, mul_neg, neg_mul, mul_inv_cancel₀ hA, one_mul, neg_smul,
    Finset.sum_neg_distrib, sub_eq_add_neg]

set_option maxHeartbeats 1400000 in
/-- Clearing the analytic determinant propagates local residue cancellation
to all frequencies having invertible period matrix. -/
theorem exists_dense_periodResidue_eq_zero (A : Point → Matrix ι ι ℂ) (f : Point → ι → ℂ)
    (C₀ : Point → V) (C : ι → Point → V)
    (hA : ∀ i j, AnalyticOnNhd ℝ (fun x => A x i j) univ)
    (hf : ∀ i, AnalyticOnNhd ℝ (fun x => f x i) univ)
    (hC₀ : AnalyticOnNhd ℝ C₀ univ) (hC : ∀ i, AnalyticOnNhd ℝ (C i) univ)
    {x₀ : Point} (hx₀ : (A x₀).det ≠ 0)
    {O : Set Point} (hO : IsOpen O) (hne : O.Nonempty)
    (hlocal : ∀ x ∈ O, (A x).det ≠ 0 ∧ periodResidue (A x) (f x) (C₀ x) (fun i => C i x) = 0) :
    ∃ U : Set Point, IsOpen U ∧ Dense U ∧
      ∀ x ∈ U, (A x).det ≠ 0 ∧ periodResidue (A x) (f x) (C₀ x) (fun i => C i x) = 0 := by
  let Δ (x : Point) : ℂ := (A x).det
  let R (x : Point) : V := clearedPeriodResidue (A x) (f x) (C₀ x) (fun i => C i x)
  have hΔ : AnalyticOnNhd ℝ Δ univ := fun x hx => analyticAt_matrix_det (fun i j => hA i j x hx)
  have hΔ₀ : Δ ≠ 0 := fun h => hx₀ (congrFun h x₀)
  have hR : AnalyticOnNhd ℝ R univ := by
    intro x hx
    let g (i : ι) (y : Point) := (A y).cramer (f y) i • C i y
    have hg (i : ι) : AnalyticAt ℝ (g i) x :=
      (analyticAt_matrix_cramer (fun i j => hA i j x hx) (fun i => hf i x hx) i).smul (hC i x hx)
    have he : (∑ i, g i) = fun y => ∑ i, g i y := by funext y; rw [Finset.sum_apply]
    have hsum : AnalyticAt ℝ (fun y => ∑ i, g i y) x :=
      he ▸ Finset.analyticAt_sum (f := g) Finset.univ (fun i _ => hg i)
    exact ((hΔ x hx).smul (hC₀ x hx)).sub hsum
  have hR₀ : EqOn R 0 O := by
    intro x hx
    have h := hlocal x hx
    change clearedPeriodResidue (A x) (f x) (C₀ x) (fun i => C i x) = 0
    rw [clearedPeriodResidue_eq _ _ _ _ h.1, h.2, smul_zero]
  have hzero := eq_zero_of_analyticOnNhd_of_nonempty_open hR hO hne hR₀
  obtain ⟨ho, hDense⟩ := isOpen_dense_nonzero_of_analyticOnNhd hΔ hΔ₀
  refine ⟨{x | Δ x ≠ 0}, ho, hDense, fun x hx => ⟨hx, ?_⟩⟩
  have hz : clearedPeriodResidue (A x) (f x) (C₀ x) (fun i => C i x) = 0 := congrFun hzero x
  rw [clearedPeriodResidue_eq _ _ _ _ hx, smul_eq_zero] at hz
  exact hz.resolve_left hx

/-- The quotient of an analytic family by the parameter difference,
after subtracting its value at the base point, is analytic at that point. -/
theorem analyticAt_dslope_real {f : ℝ → E} {x : ℝ} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (dslope f x) x := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩

end PlanarEigenvalueComparison
