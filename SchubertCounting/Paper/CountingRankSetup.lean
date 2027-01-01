module

public import SchubertCounting.Paper.CountingLatticeFinite
public import SchubertCounting.SkewFields.Main

/-!
# The setting: substitutions in the second factor

`𝔻 = SkewD k r` is the free skew field on the first letters `U_0, …, U_{r-1}` over the field of
constants `k`. For a field extension `K ⊇ k`:

* `extendD K r : 𝔻 →+* 𝔻_K` is the extension of constants (the coefficientwise inclusion
  `k((F)) → K((F))` restricted to the rational closures);
* for `n × n` matrices `C_i` over `𝔻` and `Y_i ∈ Mat_h(K)`,
  `secondMat K C Y` is `M(Y) = ∑_i C_i ⊗ Y_i` over `𝔻_K`, a matrix of size `n h`, with the row
  and column indices `(p, a)`, `p` in the first factor and `a` in the second; the entries of the
  `Y_i` commute with the letters;
* for a right subspace `L ⊆ 𝔻ⁿ`, `imgSum C L` is `C(L) = ∑_i C_i L`, and
  `defect C L = dim L - dim C(L)`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {k : Type*} [Field k] {r : ℕ}

/-- The extension of constants maps the rational closure over `k` into that over `K`. -/
theorem extendConst_mem_closure (K : Type*) [Field K] [Algebra k K]
    {x : SeriesField k (Fin r) 0} (hx : x ∈ rationalClosure k (Fin r) 0) :
    extendConst (K := K) 0 x ∈ rationalClosure K (Fin r) 0 := by
  have h : rationalClosure k (Fin r) 0 ≤
      (rationalClosure K (Fin r) 0).comap (extendConst (K := K) (ι := Fin r) 0) := by
    rw [rationalClosure, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, Subfield.mem_comap, extendConst_algebraMap]
      exact Subfield.subset_closure (Or.inl ⟨_, rfl⟩)
    · rw [SetLike.mem_coe, Subfield.mem_comap, extendConst_U]
      exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  exact h hx

/-- **Extension of constants** `𝔻 → 𝔻_K`. -/
noncomputable def extendD (K : Type*) [Field K] [Algebra k K] (r : ℕ) : SkewD k r →+* SkewD K r :=
  ((extendConst (K := K) (ι := Fin r) 0).comp (rationalClosure k (Fin r) 0).subtype).codRestrict
    (rationalClosure K (Fin r) 0) fun x => extendConst_mem_closure K x.2

variable {K : Type*} [Field K] [Algebra k K]

/-- The extension of constants fixes the letters. -/
theorem extendD_letterD (i : Fin r) : extendD K r (letterD k r i) = letterD K r i :=
  Subtype.ext (extendConst_U 0 i)

/-- The extension of constants restricts to the inclusion `k → K` on constants. -/
theorem extendD_constD (c : k) : extendD K r (constD k r c) = constD K r (algebraMap k K c) :=
  Subtype.ext (extendConst_algebraMap 0 c)

/-- The extension of constants is injective. -/
theorem extendD_injective : Function.Injective (extendD K r (k := k)) :=
  (extendD K r).injective

variable {F : Type*} [Fintype F] {n : ℕ}

/-- **`M(Y) = ∑_i C_i ⊗ Y_i`** over `𝔻_K` for `n × n` matrices `C_i` over `𝔻` and
`Y_i ∈ Mat_h(K)`; rows and columns are indexed by `(p, a)`, `p` in the first factor. -/
noncomputable def secondMat (K : Type*) [Field K] [Algebra k K]
    (C : F → Matrix (Fin n) (Fin n) (SkewD k r)) {h : ℕ} (Y : F → Matrix (Fin h) (Fin h) K) :
    Matrix (Fin n × Fin h) (Fin n × Fin h) (SkewD K r) := fun p q =>
  ∑ i, extendD K r (C i p.1 q.1) * constD K r (Y i p.2 q.2)

omit [Fintype F] in
/-- **`C(L) = ∑_i C_i L`** for a right subspace `L` of `Eⁿ`, `E` a division ring. -/
noncomputable def imgSum {E : Type*} [DivisionRing E] (C : F → Matrix (Fin n) (Fin n) E)
    (L : Submodule Eᵐᵒᵖ (Fin n → E)) : Submodule Eᵐᵒᵖ (Fin n → E) :=
  ⨆ i, L.map (mulVecRight (C i))

omit [Fintype F] in
/-- **`dim L - dim C(L)`**. -/
noncomputable def defect {E : Type*} [DivisionRing E] (C : F → Matrix (Fin n) (Fin n) E)
    (L : Submodule Eᵐᵒᵖ (Fin n → E)) : ℤ :=
  (finrank Eᵐᵒᵖ L : ℤ) - finrank Eᵐᵒᵖ (imgSum C L)

omit [Fintype F] in
/-- `C_i L ⊆ C(L)`. -/
theorem mulVec_mem_imgSum {E : Type*} [DivisionRing E] (C : F → Matrix (Fin n) (Fin n) E)
    {L : Submodule Eᵐᵒᵖ (Fin n → E)} (i : F) {x : Fin n → E} (hx : x ∈ L) :
    C i *ᵥ x ∈ imgSum C L :=
  (le_iSup (fun i => L.map (mulVecRight (C i))) i) ⟨x, hx, rfl⟩

end Counting
