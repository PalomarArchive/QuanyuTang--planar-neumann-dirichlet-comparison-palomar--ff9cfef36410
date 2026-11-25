module

public import PlanarEigenvalueComparison.ResonantCoordinates

/-! # The three bounded components of the conjugate residue -/

public noncomputable section

set_option maxSynthPendingDepth 6

open Set TopologicalSpace

namespace PlanarEigenvalueComparison

variable {Ω : Opens Point}

private theorem exists_continuous_triple_components {V X Y Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (T : V →L[ℂ] X × Y × Z) :
    ∃ (A : V →L[ℂ] X) (B : V →L[ℂ] Y) (C : V →L[ℂ] Z), ∀ v, T v = (A v, B v, C v) := by
  let N := (ContinuousLinearMap.snd ℂ X (Y × Z)).comp T
  exact ⟨(ContinuousLinearMap.fst ℂ X (Y × Z)).comp T,
    (ContinuousLinearMap.fst ℂ Y Z).comp N, (ContinuousLinearMap.snd ℂ Y Z).comp N, fun _ => rfl⟩

set_option maxHeartbeats 2700000 in
private theorem exists_conjugate_resonant_decomposition
    (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point))
    (outer : exteriorComponents (Ω : Set Point)) {κ : ℝ}
    (seed : ThresholdSeed hΩ χ outer (κ ^ 2)) (hseed : seed.K = seedFrequency κ)
    (hindex : NegativeIndexAtMost (helmholtzForm Ω (κ ^ 2)) (helmholtzSolutions Ω (κ ^ 2)) 1)
    (a : H1 Ω) (ha : a ∈ dirichletEigenspace Ω (κ ^ 2)) (hp : FirstOrderPair κ a (normalizedConjugate hΩ κ a)) :
    ∃ (b : ℂ) (d : dirichletEigenspace Ω (κ ^ 2)) (n : neumannEigenspace Ω (κ ^ 2)),
      normalizedConjugate hΩ κ a = b • planeWaveH1 hΩ.2.2.1 seed.K + d.val + n.val := by
  let g := normalizedConjugate hΩ κ a
  obtain ⟨he, hg⟩ := firstOrderPair_seed_orthogonal_null_of_H10 hΩ.2.2.1 ha.1 hp
  have hS : g ∈ seedComplement hΩ (s := κ ^ 2) seed.K := by
    rw [hseed]
    exact ⟨hp.mem_helmholtzSolutions.2, he⟩
  exact (threshold_seedCone hΩ χ outer (sq_nonneg κ) seed hindex).2 g hS hg

set_option maxHeartbeats 2700000 in
theorem exists_conjugateResidueMaps (hΩ : IsAdmissible Ω) (χ : ComponentCutoffs (Ω : Set Point))
    (outer : exteriorComponents (Ω : Set Point)) {κ : ℝ} (hκ : 0 < κ)
    (seed : ThresholdSeed hΩ χ outer (κ ^ 2)) (hseed : seed.K = seedFrequency κ)
    (hindex : NegativeIndexAtMost (helmholtzForm Ω (κ ^ 2)) (helmholtzSolutions Ω (κ ^ 2)) 1) :
    ∃ (α : H1 Ω →L[ℂ] ℂ) (Dpart : H1 Ω →L[ℂ] dirichletEigenspace Ω (κ ^ 2))
      (Npart : H1 Ω →L[ℂ] neumannEigenspace Ω (κ ^ 2)),
      ∀ a : H1 Ω, a ∈ dirichletEigenspace Ω (κ ^ 2) → FirstOrderPair κ a (normalizedConjugate hΩ κ a) →
        normalizedConjugate hΩ κ a = α a • planeWaveH1 hΩ.2.2.1 (seedFrequency κ) + (Dpart a).val + (Npart a).val := by
  obtain ⟨P, hP⟩ := exists_resonantCoordinateMap hΩ χ outer seed
  let D := dirichletEigenspace Ω (κ ^ 2)
  let N := neumannEigenspace Ω (κ ^ 2)
  let T : H1 Ω →L[ℂ] ℂ × D × N := P.comp (normalizedConjugate hΩ κ)
  obtain ⟨α, Dpart, Npart, hT⟩ := exists_continuous_triple_components T
  refine ⟨α, Dpart, Npart, fun a ha hp => ?_⟩
  obtain ⟨b, d, n, hd⟩ := exists_conjugate_resonant_decomposition hΩ χ outer seed hseed hindex a ha hp
  have hcoords : T a = (b, d, n) := by
    change P (normalizedConjugate hΩ κ a) = (b, d, n)
    rw [hd, hP]
  have htuple : (α a, Dpart a, Npart a) = (b, d, n) := (hT a).symm.trans hcoords
  have hα : α a = b := congrArg Prod.fst htuple
  have hDpart : Dpart a = d := congrArg (fun z : ℂ × D × N => z.2.1) htuple
  have hNpart : Npart a = n := congrArg (fun z : ℂ × D × N => z.2.2) htuple
  rw [hα, hDpart, hNpart, ← hseed]
  exact hd

end PlanarEigenvalueComparison
