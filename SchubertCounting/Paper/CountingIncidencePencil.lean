module

public import SchubertCounting.Paper.CountingIncidenceLetters
public import SchubertCounting.SkewFields.DivisionPencil

/-!
# The affine pencil of a row square

The initial variables are the allowed entries of the source matrix and the
additional variables are the versions of its changed coordinates. The last
equations read the chosen rows.
-/

@[expose] public section

namespace Counting.Incidence

open SkewFields

/-- Evaluate affine coefficient matrices in any ring, with letters multiplied on the right. -/
def evalOverRing {k R ι i j : Type*} [Ring k] [Ring R] [Fintype ι] (φ : k →+* R)
    (C : Option ι → Matrix i j k) (X : ι → R) : Matrix i j R :=
  fun a b => φ (C none a b) + ∑ l, φ (C (some l) a b) * X l

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n))

/-- The rows and columns of an update square on a chosen row set. -/
abbrev RowSquareIndex :=
  UIdx (schedule a a' z).length (Fintype.card (AllowedPos z)) 0

/-- The coefficient of a letter or the constant term in an update equation. -/
def entryCoeff {R α : Type*} [Ring R] [DecidableEq α] {m : ℕ}
    (index : Fin m → α) (sign : Fin m → R) (l : Option α) : UpdSystem.UEntry m → R
  | .zero => 0
  | .one => if l = none then 1 else 0
  | .neg => if l = none then -1 else 0
  | .par t => if l = some (index t) then sign t else 0

/-- The affine coefficient matrices for an incidence row square. -/
noncomputable def rowSquarePencil {R : Type*} [Ring R]
    (obs : Fin (Fintype.card (AllowedPos z)) → LowerPos n) (l : Option (ChartLetter a a' z)) :
    Matrix (RowSquareIndex a a' z) (RowSquareIndex a a' z) R :=
  let S := schedule a a' z
  fun i j => entryCoeff (scheduleLetter a a' z) (fun t => (S.get t).equationSign) l
    ((updateSystem S obs).entry i j)

/-- The update square with parameters assigned separately to the two charts. -/
noncomputable def rowSquare {R : Type*} [Ring R]
    (obs : Fin (Fintype.card (AllowedPos z)) → LowerPos n)
    (x : Fin (paramCount a z) → R) (y : Fin (paramCount a' z) → R) :
    Matrix (RowSquareIndex a a' z) (RowSquareIndex a a' z) R :=
  let S := schedule a a' z
  (updateSystem S obs).square fun t => (S.get t).coefficient (extendParams x) (extendParams y)

/-- The coefficient matrices evaluate to the update square at any assignment of letters. -/
theorem eval_rowSquarePencil_ring {k D : Type*} [Ring k] [Ring D] (φ : k →+* D)
    (obs : Fin (Fintype.card (AllowedPos z)) → LowerPos n)
    (x : Fin (paramCount a z) → D) (y : Fin (paramCount a' z) → D) :
    evalOverRing φ (rowSquarePencil a a' z obs) (Sum.elim x y) =
      rowSquare a a' z obs x y := by
  classical
  ext i j
  cases he : (updateSystem (schedule a a' z) obs).entry i j with
  | zero =>
    simp [evalOverRing, rowSquarePencil, rowSquare, UpdSystem.square, entryCoeff,
      UpdSystem.UEntry.eval, he]
  | one =>
    simp [evalOverRing, rowSquarePencil, rowSquare, UpdSystem.square, entryCoeff,
      UpdSystem.UEntry.eval, he]
  | neg =>
    simp [evalOverRing, rowSquarePencil, rowSquare, UpdSystem.square, entryCoeff,
      UpdSystem.UEntry.eval, he]
  | par t =>
    simp only [evalOverRing, rowSquarePencil, rowSquare, UpdSystem.square, entryCoeff,
      UpdSystem.UEntry.eval, he, reduceCtorEq, ite_false, map_zero, zero_add,
      Option.some.injEq]
    rw [Finset.sum_eq_single (scheduleLetter a a' z t)]
    · rw [ite_eq_left rfl]
      exact equationSign_mul_letter φ a a' z x y t
    · intro l _ hl
      rw [ite_eq_right hl, map_zero, zero_mul]
    · simp

/-- The row-square evaluation over a division ring agrees with the affine pencil evaluator. -/
theorem eval_rowSquarePencil {k D : Type*} [DivisionRing k] [DivisionRing D] (φ : k →+* D)
    (obs : Fin (Fintype.card (AllowedPos z)) → LowerPos n)
    (x : Fin (paramCount a z) → D) (y : Fin (paramCount a' z) → D) :
    evalDivisionPencil φ (rowSquarePencil a a' z obs) (Sum.elim x y) =
      rowSquare a a' z obs x y :=
  eval_rowSquarePencil_ring a a' z φ obs x y

end Counting.Incidence
