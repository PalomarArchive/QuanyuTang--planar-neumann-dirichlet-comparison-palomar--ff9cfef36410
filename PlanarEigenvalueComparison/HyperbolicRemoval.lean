module

public import PlanarEigenvalueComparison.HyperbolicPartners
public import PlanarEigenvalueComparison.IndexAdditivity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # Removing a finite isotropic space from a Hermitian form -/

@[expose] public noncomputable section

namespace PlanarEigenvalueComparison

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V]

private theorem span_orthogonal_of_pairings {q : SesqForm V} (u v : ι → V)
    (h : ∀ i j, q (u i) (v j) = 0) :
    Submodule.span ℂ (Set.range v) ≤ (Submodule.span ℂ (Set.range u)).orthogonalBilin q := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  exact Submodule.mem_orthogonalBilin_span.mpr (by rintro _ ⟨i, rfl⟩; exact h i j)

private theorem diag_of_orthogonal_combination [Fintype ι] {q : SesqForm V} (u : ι → V)
    (ho : ∀ i j, i ≠ j → q (u i) (u j) = 0) (c : ι → ℂ) :
    (q (∑ i, c i • u i) (∑ i, c i • u i)).re = ∑ i, Complex.normSq (c i) * (q (u i) (u i)).re := by
  rw [diag_sum_of_pairwise_orthogonal (q := q) Finset.univ (fun i => c i • u i)]
  · exact (map_sum Complex.reCLM _ _).trans (Finset.sum_congr rfl fun i _ => diag_smul_re q (c i) (u i))
  · intro i _ j _ hij
    simp [ho i j hij]

private theorem neg_pos_on_hyperbolic_spans [Fintype ι] {q : SesqForm V} (u : ι → V)
    (ho : ∀ i j, i ≠ j → q (u i) (u j) = 0) (a : ℝ) (hd : ∀ i, (q (u i) (u i)).re = a)
    {x : V} (hx : x ∈ Submodule.span ℂ (Set.range u)) :
    ∃ b : ℝ, 0 ≤ b ∧ (x ≠ 0 → 0 < b) ∧ (q x x).re = b * a := by
  classical
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  let b := ∑ i, Complex.normSq (c i)
  refine ⟨b, Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (c i)), ?_, ?_⟩
  · intro hn
    have hne : ∃ i, c i ≠ 0 := by
      by_contra! h
      exact hn (by simp [h])
    obtain ⟨i, hi⟩ := hne
    exact (Complex.normSq_pos.mpr hi).trans_le
      (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (c j)) (Finset.mem_univ i))
  · rw [diag_of_orthogonal_combination u ho c]
    simp only [hd, b, Finset.sum_mul]

set_option maxHeartbeats 1200000 in
private theorem exists_hyperbolic_block {q : SesqForm V} (hq : q.IsSymm) {D : Submodule ℂ V}
    [Module.Finite ℂ D] (hD : Disjoint D (radical q)) (hiso : ∀ x ∈ D, ∀ y ∈ D, q x y = 0) :
    ∃ P : Submodule ℂ V, Module.Finite ℂ P ∧ Disjoint P (P.orthogonalBilin q) ∧
      HasNegativeIndex q P (Module.finrank ℂ D) ∧ D ≤ P ∧
      D.orthogonalBilin q = D ⊔ P.orthogonalBilin q := by
  classical
  let ι := Fin (Module.finrank ℂ D)
  let d := Module.finBasis ℂ D
  obtain ⟨v, hdv, hvv⟩ := exists_hyperbolic_partners hq hD hiso d
  have hvd (i j : ι) : q (v i) (d j : V) = if i = j then 1 else 0 := by
    rw [← hq.eq, hdv j i]
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]
  let d' (i : ι) := (d i : V)
  let uMinus (i : ι) := d' i - v i
  let uPlus (i : ι) := d' i + v i
  let E := Submodule.span ℂ (Set.range uMinus)
  let F := Submodule.span ℂ (Set.range uPlus)
  let W := Submodule.span ℂ (Set.range v)
  let P := D ⊔ W
  have hdd (i j : ι) : q (d' i) (d' j) = 0 := hiso _ (d i).property _ (d j).property
  have hm (i j : ι) : q (uMinus i) (uMinus j) = if i = j then -2 else 0 := by
    by_cases h : i = j <;> simp [uMinus, map_sub, LinearMap.sub_apply, hdd, hdv, hvd, hvv, d', h] <;> norm_num
  have hp (i j : ι) : q (uPlus i) (uPlus j) = if i = j then 2 else 0 := by
    by_cases h : i = j <;> simp [uPlus, map_add, LinearMap.add_apply, hdd, hdv, hvd, hvv, d', h] <;> norm_num
  have hc (i j : ι) : q (uMinus i) (uPlus j) = 0 := by
    simp [uMinus, uPlus, map_sub, map_add, LinearMap.sub_apply, hdd, hdv, hvd, hvv, d']
  have hE : NegativeOn q E := by
    intro x hx hn
    obtain ⟨b, _, hb, he⟩ := neg_pos_on_hyperbolic_spans (q := q) uMinus
      (fun i j h => (hm i j).trans (if_neg h)) (-2) (fun i => by rw [hm, if_pos rfl]; norm_num) hx
    rw [he]
    exact mul_neg_of_pos_of_neg (hb hn) (by norm_num)
  have hFpos (x : V) (hx : x ∈ F) (hn : x ≠ 0) : 0 < (q x x).re := by
    obtain ⟨b, _, hb, he⟩ := neg_pos_on_hyperbolic_spans (q := q) uPlus
      (fun i j h => (hp i j).trans (if_neg h)) 2 (fun i => by rw [hp, if_pos rfl]; norm_num) hx
    rw [he]
    exact mul_pos (hb hn) (by norm_num)
  have hF : NonnegativeOn q F := by
    intro x hx
    by_cases hz : x = 0
    · simp [hz]
    · exact (hFpos x hx hz).le
  have hFE : F ≤ E.orthogonalBilin q := span_orthogonal_of_pairings uMinus uPlus hc
  have hbasis : D = Submodule.span ℂ (Set.range d') := by
    apply le_antisymm
    · intro x hx
      refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨fun i => d.repr ⟨x, hx⟩ i, ?_⟩
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg (fun y : D => (y : V)) (d.sum_repr ⟨x, hx⟩)
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (d i).property)
  have hP : P = E ⊔ F := by
    have he (i : ι) : d' i = (2 : ℂ)⁻¹ • (uMinus i + uPlus i) := by
      rw [show uMinus i + uPlus i = (2 : ℂ) • d' i by dsimp [uMinus, uPlus]; rw [two_smul]; abel, smul_smul]
      norm_num
    have hf (i : ι) : v i = (2 : ℂ)⁻¹ • (uPlus i - uMinus i) := by
      rw [show uPlus i - uMinus i = (2 : ℂ) • v i by dsimp [uMinus, uPlus]; rw [two_smul]; abel, smul_smul]
      norm_num
    have hmE (i : ι) : uMinus i ∈ E ⊔ F :=
      (show E ≤ E ⊔ F from le_sup_left) (Submodule.subset_span ⟨i, rfl⟩)
    have hpF (i : ι) : uPlus i ∈ E ⊔ F :=
      (show F ≤ E ⊔ F from le_sup_right) (Submodule.subset_span ⟨i, rfl⟩)
    have hdP (i : ι) : d' i ∈ P := (show D ≤ P from le_sup_left) (d i).property
    have hvP (i : ι) : v i ∈ P := (show W ≤ P from le_sup_right) (Submodule.subset_span ⟨i, rfl⟩)
    apply le_antisymm
    · have hD' : D ≤ E ⊔ F := by
        rw [hbasis]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        rw [he i]
        exact (E ⊔ F).smul_mem _ ((E ⊔ F).add_mem (hmE i) (hpF i))
      refine sup_le hD' (Submodule.span_le.mpr ?_)
      rintro _ ⟨i, rfl⟩
      rw [hf i]
      exact (E ⊔ F).smul_mem _ ((E ⊔ F).sub_mem (hpF i) (hmE i))
    · exact sup_le (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact P.sub_mem (hdP i) (hvP i)))
        (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact P.add_mem (hdP i) (hvP i)))
  have hPnondeg : Disjoint P (P.orthogonalBilin q) := by
    rw [Submodule.disjoint_def]
    intro x hx hxo
    rw [hP] at hx hxo
    obtain ⟨e, he, f, hf, rfl⟩ := Submodule.mem_sup.mp hx
    have hee := hxo e ((show E ≤ E ⊔ F from le_sup_left) he)
    rw [map_add, hFE hf e he, add_zero] at hee
    have hff := hxo f ((show F ≤ E ⊔ F from le_sup_right) hf)
    rw [map_add, hq.eq_iff.mp (hFE hf e he), zero_add] at hff
    have he₀ : e = 0 := by
      by_contra h
      simpa [hee] using hE e he h
    have hf₀ : f = 0 := by
      by_contra h
      simpa [hff] using hFpos f hf h
    simp [he₀, hf₀]
  let _ : Module.Finite ℂ E := Module.Finite.span_of_finite _ (Set.finite_range uMinus)
  let _ : Module.Finite ℂ W := Module.Finite.span_of_finite _ (Set.finite_range v)
  have hEind : LinearIndependent ℂ uMinus := LinearMap.linearIndependent_of_isOrthoᵢ
    (B := q) (fun i j hij => (hm i j).trans (if_neg hij)) (fun i => by rw [hm, if_pos rfl]; norm_num)
  have hdim : Module.finrank ℂ E = Module.finrank ℂ D := by
    rw [show E = Submodule.span ℂ (Set.range uMinus) from rfl, finrank_span_eq_card hEind]
    exact Fintype.card_fin _
  have hidx := negativeIndexAtMost_of_le_sup_nonnegative hE hF hFE hP.le
  rw [hdim] at hidx
  refine ⟨P, inferInstance, hPnondeg, ⟨hidx, ⟨E, le_sup_left.trans hP.ge, inferInstance, hE, hdim⟩⟩,
    le_sup_left, ?_⟩
  apply le_antisymm
  · intro x hx
    have hcompl := isCompl_orthogonal_of_nondegenerate hPnondeg
    have hx' : x ∈ P ⊔ P.orthogonalBilin q := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨p, hp', y, hy, rfl⟩ := Submodule.mem_sup.mp hx'
    obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.mp hp'
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
    have hz (i : ι) : c i = 0 := by
      have heq := hx (d i : V) (d i).property
      have hyi := hy (d i : V) ((show D ≤ P from le_sup_left) (d i).property)
      simp only [map_add, hiso _ (d i).property a ha, zero_add, hyi, add_zero,
        map_sum, map_smul, smul_eq_mul, hdv] at heq
      rw [Finset.sum_eq_single i] at heq
      · simpa using heq
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    simp only [hz, zero_smul, Finset.sum_const_zero, add_zero]
    exact Submodule.mem_sup.mpr ⟨a, ha, y, hy, rfl⟩
  · exact sup_le (fun x hx y hy => hiso y hy x hx) (Submodule.orthogonalBilin_le (B := q) le_sup_left)

set_option maxHeartbeats 980000 in
/-- Taking the form-orthogonal complement of a finite isotropic subspace
disjoint from the radical removes its dimension from the negative index. -/
theorem hasNegativeIndex_orthogonal_of_isotropic {q : SesqForm V} (hq : q.IsSymm)
    {D : Submodule ℂ V} [Module.Finite ℂ D] (hD : Disjoint D (radical q))
    (hiso : ∀ x ∈ D, ∀ y ∈ D, q x y = 0) {n : ℕ} (hidx : HasNegativeIndex q ⊤ n) :
    HasNegativeIndex q (D.orthogonalBilin q) (n - Module.finrank ℂ D) ∧
      D.orthogonalBilin q ⊓ (D.orthogonalBilin q).orthogonalBilin q = D ⊔ radical q := by
  obtain ⟨P, hfin, hP, hPidx, hDP, hX⟩ := exists_hyperbolic_block hq hD hiso
  let _ := hfin
  let S := P.orthogonalBilin q
  have hcompl := isCompl_orthogonal_of_nondegenerate hP
  obtain ⟨m, hm⟩ := exists_hasNegativeIndex_of_bound (hidx.1.mono (le_top (a := S)))
  have ha := hPidx.sup_of_orthogonal hq hm (le_refl S)
  rw [show P ⊔ S = ⊤ from hcompl.sup_eq_top] at ha
  have hn := ha.unique hidx
  have hminus : m = n - Module.finrank ℂ D := by omega
  have hDidx := hasNegativeIndex_zero_of_nonnegative (q := q) (S := D) (fun x hx => by rw [hiso x hx x hx]; simp)
  refine ⟨?_, ?_⟩
  · rw [hX, ← hminus, ← zero_add m]
    exact hDidx.sup_of_orthogonal hq hm (Submodule.orthogonalBilin_le (B := q) hDP)
  · let X := D.orthogonalBilin q
    change X ⊓ X.orthogonalBilin q = D ⊔ radical q
    have hDS : D ≤ X := fun x hx y hy => hiso y hy x hx
    have hSX : S ≤ X := Submodule.orthogonalBilin_le (B := q) hDP
    have hDX : D ≤ X.orthogonalBilin q := fun x hx y hy => hq.eq_iff.mp (hy x hx)
    apply le_antisymm
    · rintro x ⟨hx, hxo⟩
      have hx' : x ∈ D ⊔ S := hX ▸ hx
      obtain ⟨d, hd, s, hs, rfl⟩ := Submodule.mem_sup.mp hx'
      have hsr : s ∈ radical q := by
        rw [mem_radical]
        intro y
        have hy : y ∈ P ⊔ S := by rw [show P ⊔ S = ⊤ from hcompl.sup_eq_top]; exact Submodule.mem_top
        obtain ⟨p, hp, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
        have hws := hxo w (hSX hw)
        rw [map_add, hq.eq_iff.mp (hw d (hDP hd)), zero_add] at hws
        rw [map_add, LinearMap.add_apply, hs p hp, hws, add_zero]
      exact Submodule.mem_sup.mpr ⟨d, hd, s, hsr, rfl⟩
    · exact sup_le (le_inf hDS hDX) (le_inf (Submodule.orthogonalBilin_le (B := q) le_top)
        (Submodule.orthogonalBilin_le (B := q) le_top))

end PlanarEigenvalueComparison
