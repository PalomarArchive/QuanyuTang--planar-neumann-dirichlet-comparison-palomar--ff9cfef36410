module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Negative indices of Hermitian forms -/

@[expose] public noncomputable section

namespace PlanarEigenvalueComparison

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Complex sesquilinear forms, with conjugate linearity in the first argument. -/
abbrev SesqForm (V : Type*) [AddCommGroup V] [Module ℂ V] := V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ

/-- A subspace is negative if the form is strictly negative on its nonzero vectors. -/
def NegativeOn (q : SesqForm V) (S : Submodule ℂ V) : Prop :=
  ∀ x ∈ S, x ≠ 0 → (q x x).re < 0

/-- A subspace is nonnegative when every diagonal value there is nonnegative. -/
def NonnegativeOn (q : SesqForm V) (S : Submodule ℂ V) : Prop :=
  ∀ x ∈ S, 0 ≤ (q x x).re

/-- The dimensions of the finite-dimensional negative subspaces of `S`
are bounded by `n`. -/
def NegativeIndexAtMost (q : SesqForm V) (S : Submodule ℂ V) (n : ℕ) : Prop :=
  ∀ E : Submodule ℂ V, E ≤ S → Module.Finite ℂ E → NegativeOn q E → Module.finrank ℂ E ≤ n

/-- The bound on the negative index is attained by a subspace of dimension `n`. -/
def HasNegativeIndex (q : SesqForm V) (S : Submodule ℂ V) (n : ℕ) : Prop :=
  NegativeIndexAtMost q S n ∧
    ∃ E : Submodule ℂ V, E ≤ S ∧ Module.Finite ℂ E ∧ NegativeOn q E ∧ Module.finrank ℂ E = n

/-- Vectors orthogonal on the right to every vector. For a Hermitian form,
this is also the left radical. -/
def radical (q : SesqForm V) : Submodule ℂ V := (⊤ : Submodule ℂ V).orthogonalBilin q

theorem mem_radical {q : SesqForm V} {x : V} : x ∈ radical q ↔ ∀ y, q y x = 0 := by
  simp [radical]

/-- Pull back a sesquilinear form along a linear map. -/
def pullbackForm (q : SesqForm V) (T : W →ₗ[ℂ] V) : SesqForm W := (q.comp T).compl₂ T

@[simp]
theorem pullbackForm_apply (q : SesqForm V) (T : W →ₗ[ℂ] V) (x y : W) :
    pullbackForm q T x y = q (T x) (T y) := rfl

/-- Compression and addition of a nonnegative form do not increase the negative index. -/
theorem negativeIndexAtMost_pullback_add {q : SesqForm V} {p : SesqForm W}
    {S : Submodule ℂ V} {n : ℕ} (hq : NegativeIndexAtMost q S n)
    (T : W →ₗ[ℂ] V) (hT : LinearMap.range T ≤ S) (hp : NonnegativeOn p ⊤) :
    NegativeIndexAtMost (pullbackForm q T + p) ⊤ n := by
  intro E _ hE hneg
  let := hE
  let A : E →ₗ[ℂ] V := T.comp E.subtype
  have hneg' (x : E) (hx : (x : W) ≠ 0) : (q (A x) (A x)).re < 0 := by
    have h := hneg x x.property hx
    change (q (A x) (A x) + p x x).re < 0 at h
    rw [Complex.add_re] at h
    exact lt_of_le_of_lt (le_add_of_nonneg_right (hp x Submodule.mem_top)) h
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hn
    have h := hneg' x (fun h => hn (Subtype.ext h))
    rw [LinearMap.mem_ker.mp hx, map_zero] at h
    simp at h
  have hle : LinearMap.range A ≤ S := by
    rintro _ ⟨x, rfl⟩
    exact hT (LinearMap.mem_range_self T (x : W))
  have hnegA : NegativeOn q (LinearMap.range A) := by
    rintro _ ⟨x, rfl⟩ hx
    exact hneg' x (fun he => hx (by simp [A, he]))
  rw [(LinearEquiv.ofInjective A hinj).finrank_eq]
  exact hq _ hle inferInstance hnegA

/-- Scaling a vector scales the real diagonal by the squared scalar norm. -/
theorem diag_smul_re (q : SesqForm V) (c : ℂ) (x : V) :
    (q (c • x) (c • x)).re = Complex.normSq c * (q x x).re := by
  simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul]
  change (c * ((starRingEnd ℂ) c * q x x)).re = _
  rw [← mul_assoc, Complex.mul_conj, Complex.mul_re]
  simp

/-- The diagonal adds along an orthogonal pair. -/
theorem diag_add_of_orthogonal {q : SesqForm V} (hq : q.IsSymm) {x y : V}
    (h : q x y = 0) : q (x + y) (x + y) = q x x + q y y := by
  simp [map_add, LinearMap.add_apply, h, hq.eq_iff.mp h]

/-- On a finite sum of mutually orthogonal vectors, the form's diagonal is
the sum of the individual diagonals. -/
theorem diag_sum_of_pairwise_orthogonal {q : SesqForm V} {ι : Type*} (s : Finset ι) (u : ι → V)
    (hu : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q (u i) (u j) = 0) :
    q (∑ i ∈ s, u i) (∑ i ∈ s, u i) = ∑ i ∈ s, q (u i) (u i) := by
  classical
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i hi =>
    Finset.sum_eq_single_of_mem i hi fun j hj hji => hu j hj i hi hji

/-- An orthogonal pair of negative vectors spans a negative plane. -/
theorem exists_negativePlane {q : SesqForm V} (hq : q.IsSymm) {x y : V}
    (hx : (q x x).re < 0) (hy : (q y y).re < 0) (hxy : q x y = 0) :
    ∃ E : Submodule ℂ V, Module.Finite ℂ E ∧ NegativeOn q E ∧ Module.finrank ℂ E = 2 := by
  let T : ℂ × ℂ →ₗ[ℂ] V :=
    (LinearMap.toSpanSingleton ℂ V x).coprod (LinearMap.toSpanSingleton ℂ V y)
  have hT (a : ℂ × ℂ) : T a = a.1 • x + a.2 • y := rfl
  have hneg (a : ℂ × ℂ) (ha : a ≠ 0) : (q (T a) (T a)).re < 0 := by
    have horth : q (a.1 • x) (a.2 • y) = 0 := by simp [hxy]
    rw [hT, diag_add_of_orthogonal hq horth, Complex.add_re, diag_smul_re, diag_smul_re]
    by_cases h : a.1 = 0
    · have h₂ : a.2 ≠ 0 := fun h₂ => ha (Prod.ext h h₂)
      simpa [h] using mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr h₂) hy
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr h) hx)
        (mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) hy.le)
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    by_contra hn
    have h := hneg a hn
    rw [LinearMap.mem_ker.mp ha, map_zero] at h
    simp at h
  refine ⟨LinearMap.range T, inferInstance, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ ha
    exact hneg a (fun h => ha (by simp [h]))
  · rw [← (LinearEquiv.ofInjective T hinj).finrank_eq, Module.finrank_prod]
    simp

/-- In a nonnegative subspace, a null vector pairs to zero against the entire subspace. -/
theorem orthogonal_of_nonnegative_of_null {q : SesqForm V} (hq : q.IsSymm)
    {S : Submodule ℂ V} (hS : NonnegativeOn q S) {x : V} (hx : x ∈ S) (hxx : q x x = 0) :
    x ∈ S.orthogonalBilin q := by
  intro y hy
  by_contra h
  let r : ℝ := (q y y).re + 1
  let c : ℂ := -(r : ℂ) / q y x
  have hval : q y (c • x) = -(r : ℂ) := by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h]
  have hval' : q (c • x) y = -(r : ℂ) := by rw [← hq.eq, hval]; simp
  have hzero : q (c • x) (c • x) = 0 := by simp [hxx]
  have hnonneg := hS (y + c • x) (S.add_mem hy (S.smul_mem c hx))
  simp only [map_add, LinearMap.add_apply, hval, hval', hzero, Complex.add_re,
    Complex.neg_re, Complex.ofReal_re, add_zero] at hnonneg
  dsimp [r] at hnonneg
  linarith [hS y hy]

private theorem exists_normalized_partner {q : SesqForm V} (hq : q.IsSymm) {e : V}
    (he : e ∉ radical q) : ∃ f : V, q e f = 1 := by
  classical
  have h : ∃ f : V, q e f ≠ 0 := by
    by_contra h
    apply he
    rw [mem_radical]
    intro f
    exact hq.eq_iff.mp (not_not.mp fun hf => h ⟨f, hf⟩)
  obtain ⟨f, hf⟩ := h
  exact ⟨(q e f)⁻¹ • f, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hf]⟩

private theorem exists_negative_partner {q : SesqForm V} (hq : q.IsSymm) {e : V}
    (he : e ∉ radical q) (hee : q e e = 0) :
    ∃ f : V, q e f = 1 ∧ (q f f).re < 0 := by
  obtain ⟨f, hf⟩ := exists_normalized_partner hq he
  let r : ℝ := -((q f f).re / 2) - 1
  let f' := f + (r : ℂ) • e
  have hfe : q f e = 1 := by rw [← hq.eq, hf]; simp
  refine ⟨f', ?_, ?_⟩
  · simp [f', hf, hee]
  · change (q (f + (r : ℂ) • e) (f + (r : ℂ) • e)).re < 0
    simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
      map_smul, smul_eq_mul, hf, hfe, hee, mul_zero, mul_one, add_zero,
      Complex.conj_ofReal, Complex.add_re, Complex.ofReal_re]
    dsimp [r]
    linarith

/-- An isotropic vector outside the radical has a negative direction in its
ambient Hermitian space. -/
theorem exists_negative_vector_of_isotropic {q : SesqForm V} (hq : q.IsSymm) {e : V}
    (he : e ∉ radical q) (hee : q e e = 0) : ∃ f : V, (q f f).re < 0 := by
  obtain ⟨f, _, hf⟩ := exists_negative_partner hq he hee
  exact ⟨f, hf⟩

/-- The orthogonal complement of an isotropic nonradical vector is nonnegative
when the ambient form has negative index at most one. -/
theorem nonnegativeOn_ker_of_isotropic {q : SesqForm V} (hq : q.IsSymm)
    (hindex : NegativeIndexAtMost q ⊤ 1) {e : V} (he : e ∉ radical q) (hee : q e e = 0) :
    NonnegativeOn q (LinearMap.ker (q e)) := by
  intro x hx
  by_contra! hneg
  obtain ⟨f, hf, hfneg⟩ := exists_negative_partner hq he hee
  have hex : q e x = 0 := LinearMap.mem_ker.mp hx
  have hfe : q f e = 1 := by rw [← hq.eq, hf]; simp
  let y := x - q f x • e
  have hfy : q f y = 0 := by simp [y, hfe]
  have hxy : q x (-(q f x • e)) = 0 := by simp [hq.eq_iff.mp hex]
  have hy : (q y y).re < 0 := by
    change (q (x - q f x • e) (x - q f x • e)).re < 0
    rw [sub_eq_add_neg, diag_add_of_orthogonal hq hxy]
    simpa [hee] using hneg
  obtain ⟨E, hfin, hE, hdim⟩ := exists_negativePlane hq hfneg hy hfy
  have h := hindex E le_top hfin hE
  rw [hdim] at h
  exact (by decide : ¬ (2 : ℕ) ≤ 1) h

/-- The null vectors in the seed complement are exactly the seed line plus
the radical. This formulation uses a vector equation for membership in the sum. -/
theorem null_iff_seed_add_radical {q : SesqForm V} (hq : q.IsSymm)
    (hindex : NegativeIndexAtMost q ⊤ 1) {e x : V} (he : e ∉ radical q) (hee : q e e = 0)
    (hex : q e x = 0) : q x x = 0 ↔ ∃ (c : ℂ) (z : V), z ∈ radical q ∧ x = c • e + z := by
  constructor
  · intro hxx
    let S := LinearMap.ker (q e)
    have hortho := orthogonal_of_nonnegative_of_null hq
      (nonnegativeOn_ker_of_isotropic hq hindex he hee) (show x ∈ S from hex) hxx
    obtain ⟨f, hf⟩ := exists_normalized_partner hq he
    have hfe : q f e = 1 := by rw [← hq.eq, hf]; simp
    let z := x - q f x • e
    have hfz : q f z = 0 := by simp [z, hfe]
    refine ⟨q f x, z, mem_radical.mpr (fun y => ?_), by simp [z]⟩
    let y' := y - q e y • f
    have hy' : y' ∈ S := by
      change q e (y - q e y • f) = 0
      simp [hf]
    have hy'x : q y' x = 0 := hortho y' hy'
    have hy'e : q y' e = 0 := hq.eq_iff.mp (show q e y' = 0 from hy')
    have hy'z : q y' z = 0 := by simp [z, hy'x, hy'e]
    have hdecomp : y' + q e y • f = y := sub_add_cancel _ _
    rw [← hdecomp]
    simp [map_add, LinearMap.add_apply, hy'z, hfz]
  · rintro ⟨c, z, hz, rfl⟩
    have hcz : q (c • e) z = 0 := mem_radical.mp hz _
    have hzz : q z z = 0 := mem_radical.mp hz _
    rw [diag_add_of_orthogonal hq hcz, hzz]
    simp [hee]

/-- A finite-dimensional nondegenerate subspace splits off as an orthogonal summand. -/
theorem isCompl_orthogonal_of_nondegenerate {q : SesqForm V} {S : Submodule ℂ V}
    [Module.Finite ℂ S] (hS : Disjoint S (S.orthogonalBilin q)) : IsCompl S (S.orthogonalBilin q) := by
  let b := Module.finBasis ℂ S
  let F : V →ₗ[ℂ] (Fin (Module.finrank ℂ S) → ℂ) := LinearMap.pi fun i => q (b i : V)
  have hker (x : V) : F x = 0 ↔ x ∈ S.orthogonalBilin q := by
    constructor
    · intro hx
      let l := (q.flip x).comp S.subtype
      have hspan : Submodule.span ℂ (Set.range b) ≤ LinearMap.ker l :=
        Submodule.span_le.mpr (by
          rintro _ ⟨i, rfl⟩
          exact LinearMap.mem_ker.mpr (congrFun hx i))
      rw [b.span_eq] at hspan
      intro y hy
      exact LinearMap.mem_ker.mp (hspan (show (⟨y, hy⟩ : S) ∈ (⊤ : Submodule ℂ S) from trivial))
    · intro hx
      funext i
      exact hx (b i : V) (b i).property
  let G := F.comp S.subtype
  have hGinj : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    apply Subtype.ext
    exact Submodule.disjoint_def.mp hS (x : V) x.property ((hker x).mp (LinearMap.mem_ker.mp hx))
  have hGsurj : Function.Surjective G :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hGinj
  refine ⟨hS, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  intro x _
  obtain ⟨y, hy⟩ := hGsurj (F x)
  refine Submodule.mem_sup.mpr ⟨y, y.property, x - y, (hker (x - y)).mp ?_, ?_⟩
  · rw [map_sub, show F (y : V) = F x from hy, sub_self]
  · rw [add_comm, sub_add_cancel]

/-- Projection along a nonnegative complement bounds the index by the
dimension of the other summand. -/
theorem negativeIndexAtMost_of_isCompl_nonnegative {q : SesqForm V} {S T : Submodule ℂ V}
    [Module.Finite ℂ S] (hST : IsCompl S T) (hT : NonnegativeOn q T) :
    NegativeIndexAtMost q ⊤ (Module.finrank ℂ S) := by
  intro E _ _ hE
  let P := S.projectionOnto T hST
  let G := P.comp E.subtype
  apply LinearMap.finrank_le_finrank_of_injective (f := G)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  by_contra h
  have hxT : (x : V) ∈ T := by
    rw [← Submodule.ker_projectionOnto hST]
    exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx)
  exact (not_lt_of_ge (hT x hxT)) (hE x x.property (fun hz => h (Subtype.ext hz)))

/-- A known negative summand with a nonnegative complement attains the index. -/
theorem hasNegativeIndex_of_isCompl {q : SesqForm V} {S T : Submodule ℂ V}
    [Module.Finite ℂ S] (hST : IsCompl S T) (hS : NegativeOn q S) (hT : NonnegativeOn q T) :
    HasNegativeIndex q ⊤ (Module.finrank ℂ S) :=
  ⟨negativeIndexAtMost_of_isCompl_nonnegative hST hT, ⟨S, le_top, inferInstance, hS, rfl⟩⟩

/-- The sum of two orthogonal negative subspaces is negative. -/
theorem NegativeOn.sup_of_orthogonal {q : SesqForm V} (hq : q.IsSymm) {S T : Submodule ℂ V}
    (hS : NegativeOn q S) (hT : NegativeOn q T) (horth : T ≤ S.orthogonalBilin q) :
    NegativeOn q (S ⊔ T) := by
  intro z hz hz₀
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  have hxy : q x y = 0 := horth hy x hx
  rw [diag_add_of_orthogonal hq hxy, Complex.add_re]
  by_cases hx₀ : x = 0
  · subst x
    simpa using hT y hy (fun h => hz₀ (by simp [h]))
  have hy_nonpos : (q y y).re ≤ 0 := by
    by_cases hy₀ : y = 0
    · simp [hy₀]
    · exact (hT y hy hy₀).le
  exact add_neg_of_neg_of_nonpos (hS x hx hx₀) hy_nonpos

/-- A negative subspace has trivial intersection with its form-orthogonal complement. -/
theorem NegativeOn.disjoint_orthogonal {q : SesqForm V} {S : Submodule ℂ V} (hS : NegativeOn q S) :
    Disjoint S (S.orthogonalBilin q) := by
  rw [Submodule.disjoint_def]
  intro u hu hu'
  by_contra h
  have hn := hS u hu h
  rw [hu' u hu] at hn
  simp at hn

/-- Splitting off a finite negative subspace leaves the ambient radical unchanged
inside the form-orthogonal complement. -/
theorem mem_radical_restrict_orthogonal_iff {q : SesqForm V}
    {S : Submodule ℂ V} [Module.Finite ℂ S] (hS : NegativeOn q S)
    (u : S.orthogonalBilin q) :
    u ∈ radical (q.domRestrict₁₂ (S.orthogonalBilin q) (S.orthogonalBilin q)) ↔ (u : V) ∈ radical q := by
  rw [mem_radical, mem_radical]
  constructor
  · intro hu v
    have hc := isCompl_orthogonal_of_nondegenerate hS.disjoint_orthogonal
    have hv : v ∈ S ⊔ S.orthogonalBilin q := by rw [hc.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    have hbu : q b (u : V) = 0 := hu ⟨b, hb⟩
    rw [map_add, LinearMap.add_apply, u.property a ha, hbu, add_zero]
  · intro hu v
    exact hu v

end PlanarEigenvalueComparison
