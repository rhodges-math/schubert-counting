module

public import SchubertCounting.Paper.CountingSquareTestGeneric
public import SchubertCounting.Paper.CountingFixedJoinTuple
public import SchubertCounting.Paper.CountingFixedJoinReadback
public import SchubertCounting.Paper.CountingCoeffPathTensor
public import SchubertCounting.Paper.CountingCoeffCompressLaurent
public import SchubertCounting.Paper.CountingDetOrderBlocks

/-! # Evaluations, outputs and constant joins (§7.3)

The setting of §7.3. The division ring `𝔅` is `R`, with a central field `K`; `𝔅(π)` enters as
the Laurent series `Laur R = R((π))`, and a pencil is a family
`A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)` (`none` is the constant coefficient `A_0`).

* For a tuple `S` of `n × n` matrices over `K`, `A(S) = ∑_i A_i ⊗ S_i` is
  `tensMat A (optLetter S)`, with the pencil index first and the copy index second; at the
  generic tuple `𝖦` of size `H` it is `genEval A H` over `𝔅(𝖦)((π))`, whose reduction is
  `sqGeneric` of the reduced pencil. The output `f(S) = (η_r ⊗ Id) A(S)⁻¹ (η_c ⊗ Id)` is
  `outMat (A(S)) η_r η_c`; it does not depend on the order of the two tensor factors.
* `constJoin T B` is the constant join `T(B)`, with blocks `T_i, B_i; 0, T_i`.
* `join_pencil`: `A(T(B))` is block upper triangular with diagonal blocks `A(T)` and
  upper block `∑_i A_i ⊗ B_i`; `join_detOrder`: `orddet A(T(B)) = 2 orddet A(T)`.
* `minOrd M` is the minimum entry order and `initMat M` the initial matrix `in_π(M)`.
* `SquareTest e₀ T s H` is the conclusion of Proposition 7.40 for a tuple `T`, and
  `FixedDescends e₀` says that the elements of `𝔅_F` fixed by every ring endomorphism fixing `𝔅`
  lie in `𝔅` (the fixed ring of the Galois action, used in Lemma 7.43).
-/

@[expose] public section

namespace Counting.Preserve

open Matrix Module SkewFields CentralMultivar FixedJoin

noncomputable section

variable {K : Type*} [Field K]

section Defs

variable {R R₀ S : Type*} [DivisionRing R] [DivisionRing R₀] [DivisionRing S]
  {m a n p q : ℕ}

/-- **The evaluation at the generic tuple:** `A(𝖦) = ∑_i A_i ⊗ 𝖦_i` at size `H`, over
`𝔅(𝖦)((π))`, where the `𝖦_i` have independent central indeterminates as entries. -/
def genEval (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)) (H : ℕ) :
    Matrix (Fin a × Fin H) (Fin a × Fin H) (Laur (Frac R (FoldedPassiveVar m H))) :=
  letterTensorLaur foldedFractionConst A (scalarCentralTuple R m H)

/-- **The output** `f(S) = (η_r ⊗ Id) A(S)⁻¹ (η_c ⊗ Id)` of an evaluation `M = A(S)`;
its `(i, j)` entry is `η_r A(S)⁻¹_{i,j} η_c`. -/
def outMat (M : Matrix (Fin a × Fin n) (Fin a × Fin n) (Laur S)) (ηr ηc : Fin a → Laur S) :
    Matrix (Fin n) (Fin n) (Laur S) :=
  repeatRow ηr * Ring.inverse M * repeatCol ηc

/-- The **constant join** `T(B)`: the block upper triangular matrices `T_i, B_i; 0, T_i`. -/
def constJoin (T B : Fin m → Matrix (Fin n) (Fin n) K) :
    Fin m → Matrix (Fin (n + n)) (Fin (n + n)) K :=
  fun i => (fromBlocks (T i) (B i) 0 (T i)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The **minimum entry order** of a matrix over `S((π))`; it is `⊤` for the zero matrix. -/
def minOrd {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ (Laur S)) : WithTop ℤ :=
  Finset.univ.inf fun x : ι × κ => ordL (M x.1 x.2)

/-- The **initial matrix** `in_π(M)`: the coefficients of `π^d` for the minimum entry order
`d` of `M`. -/
def initMat {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ (Laur S)) : Matrix ι κ S :=
  laurCoeffMat M (WithTop.untopD 0 (minOrd M))

variable [Algebra K R]

/-- **The conclusion of Proposition 7.40** for a tuple `T` of size `n` over `K`: for pencils of
size at most `s` over `𝔅` in `m` variables, generic invertibility at size `H`, invertibility at
`T`, and the absence of shrunk subspaces over `𝔅_F` are equivalent. -/
def SquareTest (e₀ : R →+* R₀) (T : Fin m → Matrix (Fin n) (Fin n) K) (s H : ℕ) : Prop :=
  ∀ a, a ≤ s → ∀ A : Option (Fin m) → Matrix (Fin a) (Fin a) R,
    (IsUnit (sqGeneric A H) ↔ IsUnit (tensMat A (optLetter T))) ∧
      (IsUnit (tensMat A (optLetter T)) ↔ ∀ U : Submodule R₀ᵐᵒᵖ (Fin a → R₀),
        finrank R₀ᵐᵒᵖ U ≤ finrank R₀ᵐᵒᵖ (imgSum (fun i => (A i).map e₀) U))

end Defs

/-- **The fixed ring of `𝔅_F` is `𝔅`**: an element fixed by every ring endomorphism of `𝔅_F`
that fixes `𝔅` lies in `𝔅`. -/
def FixedDescends {R R₀ : Type*} [DivisionRing R] [DivisionRing R₀] (e₀ : R →+* R₀) : Prop :=
  ∀ y : R₀, (∀ σ : R₀ →+* R₀, (∀ x, σ (e₀ x) = e₀ x) → σ y = y) → ∃ x, e₀ x = y

section Tensor

variable {E : Type*} [DivisionRing E] [Algebra K E] {F : Type*} [Fintype F] {a n : ℕ}

/-- `tensMat` is the tensor evaluation with the identity coefficient map. -/
theorem tensMat_eq_tensor (C : F → Matrix (Fin a) (Fin a) E) (Y : F → Matrix (Fin n) (Fin n) K) :
    tensMat C Y = divisionPencilTensor (RingHom.id E) C (fun i => (Y i).map (algebraMap K E)) :=
  rfl

variable {m : ℕ}

/-- The constant join, embedded in `E`, is the ordinal join of the embedded tuples, with zero
upper block for the constant letter. -/
theorem optLetter_constJoin_map (T B : Fin m → Matrix (Fin n) (Fin n) K) (j : Option (Fin m)) :
    (optLetter (constJoin T B) j).map (algebraMap K E) =
      ordinalJoin (fun j => (optLetter T j).map (algebraMap K E))
        (fun j => (j.elim 0 B : Matrix (Fin n) (Fin n) K).map (algebraMap K E)) j := by
  cases j with
  | none =>
    rw [ordinalJoin_none _ _ (by simp [optLetter]) (by simp)]
    simp [optLetter]
  | some i =>
    simp only [optLetter, Option.elim, constJoin, ordinalJoin]
    rw [← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]

/-- The reindexing that groups the two copies of the coefficient space of a constant join. -/
def joinEquiv (a n : ℕ) : (Fin a × Fin n) ⊕ (Fin a × Fin n) ≃ Fin a × Fin (n + n) :=
  (Equiv.prodSumDistrib (Fin a) (Fin n) (Fin n)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv)

/-- **The evaluation at a constant join** is block upper triangular:
`A(T(B)) = (A(T), ∑_i A_i ⊗ B_i; 0, A(T))`. -/
theorem join_pencil (A : Option (Fin m) → Matrix (Fin a) (Fin a) E)
    (T B : Fin m → Matrix (Fin n) (Fin n) K) :
    (tensMat A (optLetter (constJoin T B))).submatrix (joinEquiv a n) (joinEquiv a n) =
      fromBlocks (tensMat A (optLetter T)) (tensMat A fun j => j.elim 0 B) 0
        (tensMat A (optLetter T)) := by
  rw [tensMat_eq_tensor, tensMat_eq_tensor, tensMat_eq_tensor]
  have h : (fun i => (optLetter (constJoin T B) i).map (algebraMap K E)) =
      ordinalJoin (fun j => (optLetter T j).map (algebraMap K E))
        (fun j => (j.elim 0 B : Matrix (Fin n) (Fin n) K).map (algebraMap K E)) :=
    funext (optLetter_constJoin_map T B)
  rw [h]
  exact divisionPencilTensor_ordinalJoin _ _ _ A

/-- If `A(T)` is invertible, so is `A(T(B))` for every constant join. -/
theorem join_isUnit {A : Option (Fin m) → Matrix (Fin a) (Fin a) E}
    {T : Fin m → Matrix (Fin n) (Fin n) K} (hT : IsUnit (tensMat A (optLetter T)))
    (B : Fin m → Matrix (Fin n) (Fin n) K) :
    IsUnit (tensMat A (optLetter (constJoin T B))) := by
  obtain ⟨u, hu⟩ := hT
  have h : IsUnit ((tensMat A (optLetter (constJoin T B))).submatrix (joinEquiv a n)
      (joinEquiv a n)) := by
    rw [join_pencil, ← hu]
    exact (upperJoinUnit u _).isUnit
  have h' := h.map (Matrix.reindexRingEquiv E (joinEquiv a n))
  simpa [Matrix.reindexRingEquiv, Matrix.reindex_apply, Matrix.submatrix_submatrix] using h'

end Tensor

section Orders

variable {R : Type*} [DivisionRing R] [Algebra K R] {a n m : ℕ}

/-- **Determinant order at a constant join:** `orddet A(T(B)) = 2 orddet A(T)`: the join factors as
`diag(A(T), A(T))` times an upper unitriangular matrix, which has determinant order zero (Lemma
7.25). -/
theorem join_detOrder {A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)}
    {T : Fin m → Matrix (Fin n) (Fin n) K} {d : ℤ} (hd : IsOrdDet (tensMat A (optLetter T)) d)
    (B : Fin m → Matrix (Fin n) (Fin n) K) :
    IsOrdDet (tensMat A (optLetter (constJoin T B))) (2 * d) := by
  obtain ⟨u, hu⟩ := hd.isUnit
  let C := tensMat A fun j => j.elim 0 B
  have hf : fromBlocks (tensMat A (optLetter T)) C 0 (tensMat A (optLetter T)) =
      fromBlocks (tensMat A (optLetter T)) 0 0 (tensMat A (optLetter T)) *
        fromBlocks 1 ((↑u⁻¹ : Matrix _ _ (Laur R)) * C) 0 1 := by
    rw [fromBlocks_multiply, ← hu]
    simp
  have h := (CostChange.IsOrdDet.fromBlocks_diag hd hd).mul (CostChange.isOrdDet_upper
    ((↑u⁻¹ : Matrix _ _ (Laur R)) * C))
  rw [← hf, ← join_pencil] at h
  have h' := h.submatrix (joinEquiv a n).symm
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at h'
  rw [add_zero] at h'
  rwa [two_mul]

end Orders

end

end Counting.Preserve
