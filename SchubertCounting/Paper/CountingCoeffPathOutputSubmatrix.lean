module

public import SchubertCounting.Paper.CountingCoeffPathTransposeCode
public import SchubertCounting.Paper.CountingFPOptColumnCodeEq

/-!
# Submatrices of represented outputs

Select inputs, transpose the coefficient borders to select outputs, then transpose
the borders back. This gives arbitrary ordered submatrices without new states.
-/

@[expose] public section

namespace Counting

open Complexity FPLinearAlgebra LinearProgramming Matrix OptFP FPNormRank SkewFields SkewFP

/-- Copy the selected input and output coordinates of an affine system. -/
def coeffOutputSubmatrixSys {K : Type} {g m p q r c : ℕ}
    (S : LinSystem K (Fin g) (Fin m) (Fin q) (Fin p)) (rows : Fin r → Fin p)
    (cols : Fin c → Fin q) :
    LinSystem K (Fin g) (Fin m) (Fin c) (Fin r) :=
  ⟨S.Q₀, S.Qℓ, S.B.submatrix id cols, S.C.submatrix rows id⟩

/-- The selected system evaluates to the corresponding submatrix of the original output. -/
theorem coeffOutputSubmatrixSys_value {K : Type} [Field K] {g m p q r c : ℕ}
    (S : LinSystem K (Fin g) (Fin m) (Fin q) (Fin p)) (rows : Fin r → Fin p) (cols : Fin c → Fin q)
    (a : Fin g → ℤ) (B : Matrix (Fin m) (Fin m) (SeriesField K (Fin g) a)) :
    (coeffOutputSubmatrixSys S rows cols).outMat a * B *
      (coeffOutputSubmatrixSys S rows cols).inMat a =
      (S.outMat a * B * S.inMat a).submatrix rows cols := by
  change (S.outMat a).submatrix rows (Equiv.refl (Fin m)) *
      B.submatrix (Equiv.refl (Fin m)) (Equiv.refl (Fin m)) *
        (S.inMat a).submatrix (Equiv.refl (Fin m)) cols = _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- The code of a selected submatrix of the output. -/
def coeffOutputSubmatrixS (F : FieldCode) (z x : List Bool) (row col : ℕ → ℕ)
    (g m p q r c : ℕ) : List Bool :=
  let x₀ := pickInputSysCode F z x col g m p q c
  let x₁ := transposeLinS F z x₀ g m p c
  let x₂ := pickInputSysCode F z x₁ row g m c p r
  transposeLinS F z x₂ g m c r

private theorem pickFinColumn_some {p r : ℕ} (idx : ℕ → ℕ) (rows : Fin r → Fin p)
    (h : ∀ i : Fin r, idx i = (rows i).val) :
    (pickFinColumn idx : Fin r → Option (Fin p)) = some ∘ rows := by
  funext i
  have hi : idx i < p := by rw [h i]; exact (rows i).isLt
  rw [pickFinColumn, dite_eq_left hi]
  congr 1
  exact Fin.ext (h i)

private theorem transpose_pickInput_twice {K : Type} [Field K] {g m p q r c : ℕ}
    (S : LinSystem K (Fin g) (Fin m) (Fin q) (Fin p))
    (rows : Fin r → Fin p) (cols : Fin c → Fin q) :
    transposeLin (pickInputSys (transposeLin (pickInputSys S (some ∘ cols))) (some ∘ rows)) =
      coeffOutputSubmatrixSys S rows cols := by
  cases S
  simp only [transposeLin, pickInputSys, coeffOutputSubmatrixSys, Matrix.transpose_transpose,
    Function.comp_apply, Option.elim_some, Matrix.transpose_apply, Matrix.neg_apply]
  congr 1
  · ext i j; simp [Function.swap]
  · ext i j; simp [Function.swap]

end Counting
