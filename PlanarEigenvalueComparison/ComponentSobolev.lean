module

public import PlanarEigenvalueComparison.OpenComponents
public import PlanarEigenvalueComparison.ClopenSobolev

/-! # Restriction to and extension from the connected components -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

def restrictToComponent (C : openComponents (Ω : Set Point)) : H1 Ω →L[ℂ] H1 (componentDomain C) :=
  restrictH1 (componentDomain_le C)

def extendFromComponent (C : openComponents (Ω : Set Point)) : H1 (componentDomain C) →L[ℂ] H1 Ω :=
  extendClopenH1 (componentDomain_le C) (isOpen_sdiff_openComponent C)

theorem restrictToComponent_mem_H10 (C : openComponents (Ω : Set Point)) {u : H1 Ω} (hu : u ∈ H10 Ω) :
    restrictToComponent C u ∈ H10 (componentDomain C) :=
  restrictH1_mem_H10_of_clopen (componentDomain_le C) (isOpen_sdiff_openComponent C) hu

theorem extendFromComponent_mem_H10 (C : openComponents (Ω : Set Point)) {u : H1 (componentDomain C)}
    (hu : u ∈ H10 (componentDomain C)) : extendFromComponent C u ∈ H10 Ω :=
  extendClopenH1_mem_H10 (componentDomain_le C) (isOpen_sdiff_openComponent C) hu

theorem restrictToComponent_extendFromComponent (C : openComponents (Ω : Set Point))
    (u : H1 (componentDomain C)) : restrictToComponent C (extendFromComponent C u) = u :=
  restrictH1_extendClopenH1 (componentDomain_le C) (isOpen_sdiff_openComponent C) u

theorem restrictToComponent_extendFromComponent_of_ne {C D : openComponents (Ω : Set Point)} (hne : C ≠ D)
    (u : H1 (componentDomain C)) : restrictToComponent D (extendFromComponent C u) = 0 :=
  restrictH1_extendClopenH1_eq_zero_of_disjoint (componentDomain_le C) (isOpen_sdiff_openComponent C)
    (componentDomain_le D) (disjoint_openComponents hne) u

theorem helmholtzForm_extendFromComponent_left (C : openComponents (Ω : Set Point))
    (s : ℝ) (u : H1 (componentDomain C)) (v : H1 Ω) :
    helmholtzForm Ω s (extendFromComponent C u) v =
      helmholtzForm (componentDomain C) s u (restrictToComponent C v) :=
  helmholtzForm_extendClopenH1_left (componentDomain_le C) (isOpen_sdiff_openComponent C) s u v

theorem helmholtzForm_extendFromComponent_right (C : openComponents (Ω : Set Point))
    (s : ℝ) (u : H1 Ω) (v : H1 (componentDomain C)) :
    helmholtzForm Ω s u (extendFromComponent C v) =
      helmholtzForm (componentDomain C) s (restrictToComponent C u) v :=
  helmholtzForm_extendClopenH1_right (componentDomain_le C) (isOpen_sdiff_openComponent C) s u v

set_option maxHeartbeats 850000 in
theorem eq_of_restrictToComponents_eq [Countable (openComponents (Ω : Set Point))] {u v : H1 Ω}
    (h : ∀ C : openComponents (Ω : Set Point), restrictToComponent C u = restrictToComponent C v) : u = v := by
  apply H1.value_injective Ω
  apply Lp.ext
  let f : Point → ℂ := H1.value Ω u
  let g : Point → ℂ := H1.value Ω v
  change f =ᵐ[volume.restrict (Ω : Set Point)] g
  rw [← iUnion_openComponents Ω]
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro C
  have hval : restrictL2 (componentDomain_le C) (H1.value Ω u) =
      restrictL2 (componentDomain_le C) (H1.value Ω v) := by
    have heq := congrArg (H1.value (componentDomain C)) (h C)
    simpa only [restrictToComponent, value_restrictH1] using heq
  have hu := restrictL2_ae (componentDomain_le C) (H1.value Ω u)
  rw [hval] at hu
  exact hu.symm.trans (restrictL2_ae (componentDomain_le C) (H1.value Ω v))

theorem restrictToComponent_sum_extend [Fintype (openComponents (Ω : Set Point))]
    (u : ∀ C : openComponents (Ω : Set Point), H1 (componentDomain C)) (C : openComponents (Ω : Set Point)) :
    restrictToComponent C (∑ D, extendFromComponent D (u D)) = u C := by
  classical
  rw [map_sum, Finset.sum_eq_single C]
  · exact restrictToComponent_extendFromComponent C (u C)
  · intro D _ hne
    exact restrictToComponent_extendFromComponent_of_ne hne (u D)
  · simp

end PlanarEigenvalueComparison
