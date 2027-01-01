module

public import SchubertCounting.Paper.CountingCoeffPathConstant

/-!
# Equality of affine outputs at common full points

The difference of two affine outputs is the output of their direct sum, with the
second output map negated. The bordered-rank criterion transfers its vanishing
to a common full tensor point.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {E S T ι G m m' n : Type*} [DivisionRing E] [DivisionRing S] [DivisionRing T]
  [Group G] [Fintype ι] [DecidableEq ι] {h : ℕ}

private theorem pencil_pair {φ : E →+* S} {P : FreeProj ι G} {word : G →* S}
    (F : LetterCoefficients φ P word) (C : Option ι → Matrix m m E)
    (C' : Option ι → Matrix m' m' E) :
    F.pencil (fun f => fromBlocks (C f) 0 0 (C' f)) =
      fromBlocks (F.pencil C) 0 0 (F.pencil C') := by
  ext (i | i) (j | j) <;> simp [LetterCoefficients.pencil, evalDivisionPencil]

omit [DecidableEq ι] in
private theorem tensor_pair (φ : E →+* T)
    (C : Option ι → Matrix m m E) (C' : Option ι → Matrix m' m' E)
    (Y : Option ι → Matrix (Fin h) (Fin h) T) :
    divisionPencilTensor φ (fun f => fromBlocks (C f) 0 0 (C' f)) Y =
      (fromBlocks (divisionPencilTensor φ C Y) 0 0 (divisionPencilTensor φ C' Y)).submatrix
        (Equiv.sumProdDistrib m m' (Fin h)) (Equiv.sumProdDistrib m m' (Fin h)) := by
  ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> simp [divisionPencilTensor, Equiv.sumProdDistrib]

private theorem tensorBorderBlock_fromRows (φ : E →+* T) (B : Matrix m n E)
    (B' : Matrix m' n E) (Z : Matrix (Fin h) (Fin h) T) :
    tensorBorderBlock φ (fromRows B B') Z =
      (fromRows (tensorBorderBlock φ B Z) (tensorBorderBlock φ B' Z)).submatrix
        (Equiv.sumProdDistrib m m' (Fin h)) id := by
  ext ⟨i | i, a⟩ ⟨j, b⟩ <;> rfl

private theorem tensorBorderBlock_fromCols (φ : E →+* T) (U : Matrix n m E)
    (U' : Matrix n m' E) (Z : Matrix (Fin h) (Fin h) T) :
    tensorBorderBlock φ (fromCols U U') Z =
      (fromCols (tensorBorderBlock φ U Z) (tensorBorderBlock φ U' Z)).submatrix
        id (Equiv.sumProdDistrib m m' (Fin h)) := by
  ext ⟨i, a⟩ ⟨j | j, b⟩ <;> rfl

private theorem tensorBorderBlock_neg (φ : E →+* T) (U : Matrix n m E)
    (Z : Matrix (Fin h) (Fin h) T) :
    tensorBorderBlock φ (-U) Z = -tensorBorderBlock φ U Z := by
  ext i j
  simp [tensorBorderBlock]

variable [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] [Fintype n] [DecidableEq n]

/-- Two affine outputs that agree over the free letters agree under a central substitution
where both square pencils and the constant letter are invertible. -/
theorem affine_outputs_eq_at_tensor {φ : E →+* S} {P : FreeProj ι G} {word : G →* S}
    (F : LetterCoefficients φ P word) (ψ : E →+* T)
    (C : Option ι → Matrix m m E) (C' : Option ι → Matrix m' m' E)
    (B : Matrix m n E) (B' : Matrix m' n E) (U : Matrix n m E) (U' : Matrix n m' E)
    (Y : Option ι → Matrix (Fin h) (Fin h) T) (hY : ∀ f a b c, Commute (Y f a b) (ψ c))
    (h0 : IsUnit (Y none)) {Ai : Matrix m m S} {Aj : Matrix m' m' S}
    (hA : F.pencil C * Ai = 1) (hA' : F.pencil C' * Aj = 1)
    (hD : U.map φ * Ai * B.map φ = U'.map φ * Aj * B'.map φ)
    {Qi : Matrix (m × Fin h) (m × Fin h) T} {Qj : Matrix (m' × Fin h) (m' × Fin h) T}
    (hQ : divisionPencilTensor ψ C Y * Qi = 1) (hQ' : divisionPencilTensor ψ C' Y * Qj = 1) :
    tensorBorderBlock ψ U (1 : Matrix (Fin h) (Fin h) T) * Qi * tensorBorderBlock ψ B 1 =
      tensorBorderBlock ψ U' (1 : Matrix (Fin h) (Fin h) T) * Qj * tensorBorderBlock ψ B' 1 := by
  let Csum : Option ι → Matrix (m ⊕ m') (m ⊕ m') E :=
    fun f => fromBlocks (C f) 0 0 (C' f)
  have hg : F.pencil Csum * fromBlocks Ai 0 0 Aj = 1 := by
    unfold Csum
    rw [pencil_pair, Matrix.fromBlocks_multiply]
    simp [hA, hA']
  have hsum : (fromCols U (-U')).map φ * fromBlocks Ai 0 0 Aj * (fromRows B B').map φ = 0 := by
    rw [fromCols_map, fromRows_map, Matrix.map_neg, fromCols_mul_fromBlocks]
    · simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, fromCols_mul_fromRows]
      rw [hD, add_neg_cancel]
    · exact map_neg φ
  let e := Equiv.sumProdDistrib m m' (Fin h)
  let Qsum := (fromBlocks Qi 0 0 Qj).submatrix e e
  have ht : divisionPencilTensor ψ Csum Y * Qsum = 1 := by
    unfold Csum Qsum e
    rw [tensor_pair, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp [hQ, hQ', Matrix.submatrix_one_equiv]
  have hz := zero_output_at_tensor F ψ Csum (fromRows B B') (fromCols U (-U')) Y hY h0 hg hsum ht
  unfold Qsum e at hz
  rw [tensorBorderBlock_fromCols, tensorBorderBlock_fromRows, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, tensorBorderBlock_neg,
    fromCols_mul_fromBlocks] at hz
  exact sub_eq_zero.mp (by
    simpa only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul,
      fromCols_mul_fromRows, sub_eq_add_neg] using hz)

end Counting
