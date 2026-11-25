module

public import PlanarEigenvalueComparison.PlaneWaveIndependence
public import PlanarEigenvalueComparison.CompactForm
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Finiteness.Cofinite
import Mathlib.RingTheory.Finiteness.Finsupp

/-! # Selecting a plane-wave seed outside a finite family of traces -/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 5

open Set TopologicalSpace

namespace PlanarEigenvalueComparison

variable {M : Opens Point} {T : Type*} [AddCommGroup T] [Module ℂ T]

set_option maxHeartbeats 1900000 in
/-- A trace map whose kernel among Helmholtz solutions is Dirichlet
cannot map an entire frequency circle into a fixed finite-dimensional space. -/
theorem exists_planeWave_trace_outside_finite (hM : IsAdmissible M) {s : ℝ} (hs : 0 < s)
    (trace : H1 M →ₗ[ℂ] T) (F : Submodule ℂ T) [Module.Finite ℂ F]
    (E : Submodule ℂ (H1 M))
    (hE : ∀ K : Point, ‖K‖ ^ 2 = s → planeWaveH1 hM.2.2.1 K ∈ E)
    (hzero : ∀ u ∈ helmholtzSolutions M s, u ∈ E → trace u = 0 → u ∈ H10 M) :
    ∃ K : Point, ‖K‖ ^ 2 = s ∧ trace (planeWaveH1 hM.2.2.1 K) ∉ F := by
  let S := (helmholtzSolutions M s ⊓ E) ⊓ F.comap trace
  let A : S →ₗ[ℂ] F := (trace.comp S.subtype).codRestrict F fun u => u.property.2
  let D := dirichletEigenspace M s
  let _ : Module.Finite ℂ D := finite_weakEigenspace (H10.isCompactOperator_value M hM.2.2.1 hM.2.2.2) s
  let B : A.ker →ₗ[ℂ] H1 M := S.subtype.comp A.ker.subtype
  have hD (u : A.ker) : B u ∈ D := by
    have hsol : B u ∈ helmholtzSolutions M s := u.val.property.1.1
    have htr : trace (B u) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp u.property)
    exact ⟨hzero (B u) hsol u.val.property.1.2 htr, hsol⟩
  have hB : Function.Injective (B.codRestrict D hD) := by
    intro u v huv
    have he : ((u.val : S) : H1 M) = ((v.val : S) : H1 M) :=
      congrArg (fun x : D => (x : H1 M)) huv
    exact Subtype.ext (Subtype.ext he)
  let _ : Module.Finite ℂ A.ker := Module.Finite.of_injective (B.codRestrict D hD) hB
  let _ : Module.Finite ℂ (S ⧸ A.ker) := Module.Finite.equiv A.quotKerEquivRange.symm
  let _ : Module.Finite ℂ S := Module.Finite.of_submodule_quotient A.ker
  by_contra! h
  let n := Module.finrank ℂ S + 1
  let K (i : Fin n) := sphereFrequencies s i.val
  have hK (i : Fin n) : ‖K i‖ ^ 2 = s := norm_sq_sphereFrequencies hs.le i.val
  let e (i : Fin n) : S := ⟨planeWaveH1 hM.2.2.1 (K i),
    ⟨planeWaveH1_mem_helmholtzSolutions hM.2.2.1 s (K i) (hK i), hE (K i) (hK i)⟩, h (K i) (hK i)⟩
  have hinj : Function.Injective (fun i => K i 0) :=
    (injective_firstCoordinate_sphereFrequencies hs).comp Fin.val_injective
  have hLI : LinearIndependent ℂ (fun i => (e i : H1 M)) :=
    linearIndependent_planeWaveH1_of_coordinate hM.2.2.1 hM.2.1.nonempty K hinj
  have hLI' : LinearIndependent ℂ e := hLI.of_comp S.subtype
  have hdim := hLI'.fintype_card_le_finrank
  simp only [Fintype.card_fin, n] at hdim
  omega

end PlanarEigenvalueComparison
