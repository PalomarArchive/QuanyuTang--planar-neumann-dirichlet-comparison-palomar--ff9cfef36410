module

public import PlanarEigenvalueComparison.HermitianIndex
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/-! # Negative index under orthogonal sums and restriction -/

@[expose] public noncomputable section

namespace PlanarEigenvalueComparison

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem NegativeIndexAtMost.mono {q : SesqForm V} {S T : Submodule ℂ V} {n : ℕ}
    (h : NegativeIndexAtMost q S n) (hTS : T ≤ S) : NegativeIndexAtMost q T n :=
  fun E hET hfin hneg => h E (hET.trans hTS) hfin hneg

theorem HasNegativeIndex.unique {q : SesqForm V} {S : Submodule ℂ V} {m n : ℕ}
    (hm : HasNegativeIndex q S m) (hn : HasNegativeIndex q S n) : m = n := by
  obtain ⟨E, hE, hfinE, hnegE, hrE⟩ := hm.2
  obtain ⟨F, hF, hfinF, hnegF, hrF⟩ := hn.2
  exact le_antisymm (hrE ▸ hn.1 E hE hfinE hnegE) (hrF ▸ hm.1 F hF hfinF hnegF)

/-- The form viewed on a subspace has the same negative index as the ambient
form restricted to vectors of that subspace. -/
theorem HasNegativeIndex.of_subtype {q : SesqForm V} {S : Submodule ℂ V} {n : ℕ}
    (h : HasNegativeIndex (pullbackForm q S.subtype) ⊤ n) : HasNegativeIndex q S n := by
  constructor
  · intro E hES hfin hneg
    let _ := hfin
    let j : E →ₗ[ℂ] S := Submodule.inclusion hES
    have hj : Function.Injective j := by
      intro x y he
      exact Subtype.ext (congrArg (fun z : S => (z : V)) he)
    let E' := j.range
    have hE' : NegativeOn (pullbackForm q S.subtype) E' := by
      rintro _ ⟨x, rfl⟩ hx
      exact hneg x x.property (fun hz => hx (by apply Subtype.ext; exact hz))
    have hn := h.1 E' le_top inferInstance hE'
    exact le_trans (LinearEquiv.ofInjective j hj).finrank_eq.le hn
  · obtain ⟨E, _, hfin, hneg, hdim⟩ := h.2
    let _ := hfin
    let E' := E.map S.subtype
    let e := Submodule.equivMapOfInjective S.subtype Subtype.coe_injective E
    have hES : E' ≤ S := by
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    have hE' : NegativeOn q E' := by
      rintro _ ⟨x, hx, rfl⟩ hn
      have hx₀ : x ≠ 0 := fun hz => hn (by simp [hz])
      exact hneg x hx hx₀
    exact ⟨E', hES, inferInstance, hE', e.finrank_eq.symm.trans hdim⟩

theorem exists_hasNegativeIndex_of_bound {q : SesqForm V} {S : Submodule ℂ V} {bound : ℕ}
    (hb : NegativeIndexAtMost q S bound) : ∃ n, HasNegativeIndex q S n := by
  classical
  let P (n : ℕ) := ∃ E : Submodule ℂ V, E ≤ S ∧ Module.Finite ℂ E ∧ NegativeOn q E ∧ Module.finrank ℂ E = n
  let n := Nat.findGreatest P bound
  have h₀ : P 0 := ⟨⊥, bot_le, inferInstance,
    fun x hx hx₀ => (hx₀ ((Submodule.mem_bot ℂ).mp hx)).elim, finrank_bot _ _⟩
  have hn : P n := Nat.findGreatest_spec (Nat.zero_le bound) h₀
  exact ⟨n, fun E hE hf hneg => Nat.le_findGreatest (hb E hE hf hneg) ⟨E, hE, hf, hneg, rfl⟩, hn⟩

theorem NegativeOn.span_singleton {q : SesqForm V} {x : V} (hx : (q x x).re < 0) :
    NegativeOn q (ℂ ∙ x) := by
  intro y hy hy₀
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hc : c ≠ 0 := fun h => hy₀ (by simp [h])
  rw [diag_smul_re]
  exact mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr hc) hx

theorem isComplOrthogonal_le_sup {q : SesqForm V} {E S : Submodule ℂ V} [Module.Finite ℂ E]
    (hE : NegativeOn q E) (hES : E ≤ S) : S = E ⊔ (S ⊓ E.orthogonalBilin q) := by
  have hsplit := isCompl_orthogonal_of_nondegenerate hE.disjoint_orthogonal
  apply le_antisymm _ (sup_le hES inf_le_left)
  intro x hx
  have hxt : x ∈ E ⊔ E.orthogonalBilin q := by rw [hsplit.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨e, he, v, hv, rfl⟩ := Submodule.mem_sup.mp hxt
  have hvS : v ∈ S := by simpa using S.sub_mem hx (hES he)
  exact Submodule.mem_sup.mpr ⟨e, he, v, ⟨hvS, hv⟩, rfl⟩

theorem nonnegativeOn_orthogonalWithin_of_maximal {q : SesqForm V} (hq : q.IsSymm)
    {E S : Submodule ℂ V} [Module.Finite ℂ E] (hE : NegativeOn q E) (hES : E ≤ S)
    (hidx : NegativeIndexAtMost q S (Module.finrank ℂ E)) : NonnegativeOn q (S ⊓ E.orthogonalBilin q) := by
  intro x hx
  by_contra! h
  have hx₀ : x ≠ 0 := fun hz => by simp [hz] at h
  let L := ℂ ∙ x
  have hL : L ≤ E.orthogonalBilin q := (Submodule.span_singleton_le_iff_mem x _).mpr hx.2
  have hLS : L ≤ S := (Submodule.span_singleton_le_iff_mem x _).mpr hx.1
  have hd : Disjoint E L := hE.disjoint_orthogonal.mono_right hL
  have hr := Submodule.finrank_sup_add_finrank_inf_eq E L
  rw [hd.eq_bot, finrank_bot, add_zero, finrank_span_singleton hx₀] at hr
  have hle := hidx (E ⊔ L) (sup_le hES hLS) inferInstance (hE.sup_of_orthogonal hq (NegativeOn.span_singleton h) hL)
  omega

theorem NonnegativeOn.sup_of_orthogonal {q : SesqForm V} (hq : q.IsSymm) {S T : Submodule ℂ V}
    (hS : NonnegativeOn q S) (hT : NonnegativeOn q T) (horth : T ≤ S.orthogonalBilin q) :
    NonnegativeOn q (S ⊔ T) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  rw [diag_add_of_orthogonal hq (horth hy x hx), Complex.add_re]
  exact add_nonneg (hS x hx) (hT y hy)

/-- A negative finite-dimensional summand bounds the index whenever the other
summand is nonnegative and orthogonal to it. -/
theorem negativeIndexAtMost_of_le_sup_nonnegative {q : SesqForm V} {E F S : Submodule ℂ V}
    [Module.Finite ℂ E] (hE : NegativeOn q E) (hF : NonnegativeOn q F)
    (horth : F ≤ E.orthogonalBilin q) (hsub : S ≤ E ⊔ F) : NegativeIndexAtMost q S (Module.finrank ℂ E) := by
  intro W hW _ hneg
  let C := E.orthogonalBilin q
  have hEC : IsCompl E C := isCompl_orthogonal_of_nondegenerate hE.disjoint_orthogonal
  let P := E.projectionOnto C hEC
  let G := P.comp W.subtype
  apply LinearMap.finrank_le_finrank_of_injective (f := G)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hPx : P (x : V) = 0 := LinearMap.mem_ker.mp hx
  obtain ⟨e, he, f, hf, heq⟩ := Submodule.mem_sup.mp (hsub (hW x.property))
  have hPe : P e = ⟨e, he⟩ := Submodule.projectionOnto_apply_of_mem_left hEC he
  have hPf : P f = 0 := Submodule.projectionOnto_apply_of_mem_right hEC (horth hf)
  have he₀ : e = 0 := by
    rw [← heq, map_add, hPe, hPf, add_zero] at hPx
    exact congrArg (fun v : E => (v : V)) hPx
  have hef : f = (x : V) := by simpa only [he₀, zero_add] using heq
  have hxF : (x : V) ∈ F := hef ▸ hf
  by_contra hx₀
  exact (not_lt_of_ge (hF x hxF)) (hneg x x.property (fun h => hx₀ (Subtype.ext h)))

set_option maxHeartbeats 650000 in
/-- Negative indices add on form-orthogonal subspaces. -/
theorem HasNegativeIndex.sup_of_orthogonal {q : SesqForm V} (hq : q.IsSymm)
    {S T : Submodule ℂ V} {m n : ℕ} (hS : HasNegativeIndex q S m) (hT : HasNegativeIndex q T n)
    (horth : T ≤ S.orthogonalBilin q) : HasNegativeIndex q (S ⊔ T) (m + n) := by
  obtain ⟨E, hES, hfinE, hnegE, hrE⟩ := hS.2
  obtain ⟨F, hFT, hfinF, hnegF, hrF⟩ := hT.2
  let _ := hfinE
  let _ := hfinF
  let S₀ := S ⊓ E.orthogonalBilin q
  let T₀ := T ⊓ F.orthogonalBilin q
  have hEF : F ≤ E.orthogonalBilin q := hFT.trans (horth.trans (Submodule.orthogonalBilin_le (B := q) hES))
  have hneg := hnegE.sup_of_orthogonal hq hnegF hEF
  have hd : Disjoint E F := hnegE.disjoint_orthogonal.mono_right hEF
  have hr := Submodule.finrank_sup_add_finrank_inf_eq E F
  rw [hd.eq_bot, finrank_bot, add_zero, hrE, hrF] at hr
  have hS₀ : NonnegativeOn q S₀ := nonnegativeOn_orthogonalWithin_of_maximal hq hnegE hES (hrE.symm ▸ hS.1)
  have hT₀ : NonnegativeOn q T₀ := nonnegativeOn_orthogonalWithin_of_maximal hq hnegF hFT (hrF.symm ▸ hT.1)
  have hnonneg := hS₀.sup_of_orthogonal hq hT₀ (inf_le_left.trans
    (horth.trans (Submodule.orthogonalBilin_le (B := q) inf_le_left)))
  have horth₀ : S₀ ⊔ T₀ ≤ (E ⊔ F).orthogonalBilin q := by
    rw [Submodule.orthogonalBilin_sup]
    refine sup_le (le_inf inf_le_right ?_) (le_inf ?_ inf_le_right)
    · intro x hx y hy
      exact hq.eq_iff.mp (horth (hFT hy) x hx.1)
    · intro x hx y hy
      exact horth hx.1 y (hES hy)
  have hsum : S ⊔ T ≤ (E ⊔ F) ⊔ (S₀ ⊔ T₀) := by
    have he : S = E ⊔ S₀ := isComplOrthogonal_le_sup hnegE hES
    have hf : T = F ⊔ T₀ := isComplOrthogonal_le_sup hnegF hFT
    rw [he, hf, sup_sup_sup_comm]
  have hbound := negativeIndexAtMost_of_le_sup_nonnegative hneg hnonneg horth₀ hsum
  rw [hr] at hbound
  exact ⟨hbound, ⟨E ⊔ F, sup_le_sup hES hFT, inferInstance, hneg, hr⟩⟩

theorem hasNegativeIndex_zero_of_nonnegative {q : SesqForm V} {S : Submodule ℂ V}
    (hS : NonnegativeOn q S) : HasNegativeIndex q S 0 := by
  refine ⟨fun E hE _ hneg => ?_, ⟨⊥, bot_le, inferInstance, ?_, finrank_bot _ _⟩⟩
  · have hz : E = ⊥ := (Submodule.eq_bot_iff E).mpr fun x hx => by
      by_contra h
      exact (not_lt_of_ge (hS x (hE hx))) (hneg x hx h)
    simp [hz]
  · intro x hx hx₀
    exact (hx₀ ((Submodule.mem_bot ℂ).mp hx)).elim

end PlanarEigenvalueComparison
