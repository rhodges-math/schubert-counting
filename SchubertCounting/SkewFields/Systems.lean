module

public import SchubertCounting.SkewFields.Pencil
public import SchubertCounting.SkewFields.Closure
public import Mathlib.Data.Matrix.Block

/-! # Linear systems for rational expressions

A rational expression is represented by a system `Q y = B x` with output
`C y`, where `Q` is an affine pencil with constant coefficients and `B`, `C` are constant
(`SkewFields.RatExpr.pen`, `SkewFields.RatExpr.colV`, `SkewFields.RatExpr.rowV`): a constant or a
letter is copied into an unknown, sums and products use block diagonal and block triangular
systems, and an inverse borders the system of its operand by its output and input.

In a division ring that is a `k`-algebra, a square matrix is invertible exactly when its right
kernel is zero (`SkewFields.isUnit_iff_mulVec_eq_zero`). If an expression evaluates to `x`, its
system is invertible and has output `x` (`SkewFields.RatExpr.Eval.realizes`). An expression is
defined exactly when the bordered systems of all its inverses are invertible
(`SkewFields.RatExpr.exists_eval_iff_good`), and a defined expression vanishes exactly when its own
bordered system is singular (`SkewFields.RatExpr.eval_eq_zero_iff`).
-/

@[expose] public section

namespace SkewFields

open Matrix MulOpposite

section Unit

variable {E : Type*} [DivisionRing E] {n : Type*} [Fintype n] [DecidableEq n]

/-- A square matrix over a division ring with trivial kernel has a right inverse. -/
theorem exists_mul_eq_one_of_ker (A : Matrix n n E) (h : ∀ f, A *ᵥ f = 0 → f = 0) :
    ∃ M : Matrix n n E, A * M = 1 := by
  have hinj : Function.Injective (mulVecRight A) := fun f g hfg => by
    have : A *ᵥ (f - g) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr hfg
    exact sub_eq_zero.mp (h _ this)
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  choose c hc using fun j : n => hsurj (Pi.single j 1)
  refine ⟨Matrix.of fun x j => c j x, ?_⟩
  ext x j
  have := congrFun (hc j) x
  rw [mulVecRight_apply] at this
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply]
  rw [show (∑ y, A x y * c j y) = (A *ᵥ c j) x from rfl, this, Pi.single_apply]

/-- Over a division ring a square matrix is invertible exactly when its right kernel is zero. -/
theorem isUnit_iff_mulVec_eq_zero (A : Matrix n n E) :
    IsUnit A ↔ ∀ f, A *ᵥ f = 0 → f = 0 := by
  constructor
  · rintro ⟨u, rfl⟩ f hf
    have := congrArg (fun v => (↑u⁻¹ : Matrix n n E) *ᵥ v) hf
    simpa [Matrix.mulVec_mulVec] using this
  · intro h
    obtain ⟨M, hM⟩ := exists_mul_eq_one_of_ker A h
    obtain ⟨N, hN⟩ := exists_mul_eq_one_of_ker M fun f hf => by
      have := congrArg (fun v => A *ᵥ v) hf
      simpa [Matrix.mulVec_mulVec, hM] using this
    have hAN : A = N := by rw [← Matrix.mul_one A, ← hN, ← Matrix.mul_assoc, hM, Matrix.one_mul]
    exact ⟨⟨A, M, hM, by rw [hAN]; exact hN⟩, rfl⟩

end Unit

section Blocks

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E] {ι : Type*} [Fintype ι]
  {l m n o : Type*}

/-- A pencil with block coefficients evaluates blockwise. -/
theorem evalPencil_fromBlocks (A : Option ι → Matrix n l k) (B : Option ι → Matrix n m k)
    (C : Option ι → Matrix o l k) (D : Option ι → Matrix o m k) (X : ι → E) :
    evalPencil (fun j => fromBlocks (A j) (B j) (C j) (D j)) X =
      fromBlocks (evalPencil A X) (evalPencil B X) (evalPencil C X) (evalPencil D X) := by
  ext (x | x) (y | y) <;> simp [evalPencil]

/-- A constant pencil evaluates to its image. -/
theorem evalPencil_const (C : Matrix m n k) (X : ι → E) :
    evalPencil (fun j => if j = none then C else 0) X = C.map (algebraMap k E) := by
  ext x y
  simp [evalPencil]

/-- The pencil with zero coefficients is zero. -/
theorem evalPencil_zero (X : ι → E) :
    evalPencil (fun _ => (0 : Matrix m n k)) X = 0 := by
  ext x y
  simp [evalPencil]

/-- The constant column of a pair of columns is the pair of constant columns. -/
theorem constCol_sumElim (v : m → k) (w : n → k) :
    (constCol (Sum.elim v w) : m ⊕ n → E) = Sum.elim (constCol v) (constCol w) := by
  ext (x | x) <;> rfl

/-- Multiplication by a matrix commutes with right scaling of columns. -/
theorem mulVec_mul_right [Fintype n] (A : Matrix m n E) (z : n → E) (y : E) :
    A *ᵥ (fun t => z t * y) = fun x => (A *ᵥ z) x * y := by
  ext x
  simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

end Blocks

namespace RatExpr

variable {k ι : Type*}

/-- The unknowns of the system of an expression: two for a constant or a letter, and one more
for each inverse. -/
@[reducible] def Idx : RatExpr k ι → Type
  | const _ => Unit ⊕ Unit
  | letter _ => Unit ⊕ Unit
  | add f g => Idx f ⊕ Idx g
  | mul f g => Idx f ⊕ Idx g
  | inv f => Idx f ⊕ Unit

/-- The unknowns form a finite type. -/
@[reducible] instance idxFintype : (e : RatExpr k ι) → Fintype e.Idx
  | const _ => inferInstanceAs (Fintype (Unit ⊕ Unit))
  | letter _ => inferInstanceAs (Fintype (Unit ⊕ Unit))
  | add f g => letI := idxFintype f; letI := idxFintype g
      inferInstanceAs (Fintype (Idx f ⊕ Idx g))
  | mul f g => letI := idxFintype f; letI := idxFintype g
      inferInstanceAs (Fintype (Idx f ⊕ Idx g))
  | inv f => letI := idxFintype f; inferInstanceAs (Fintype (Idx f ⊕ Unit))

/-- The unknowns have decidable equality. -/
@[reducible] instance idxDecidableEq : (e : RatExpr k ι) → DecidableEq e.Idx
  | const _ => inferInstanceAs (DecidableEq (Unit ⊕ Unit))
  | letter _ => inferInstanceAs (DecidableEq (Unit ⊕ Unit))
  | add f g => letI := idxDecidableEq f; letI := idxDecidableEq g
      inferInstanceAs (DecidableEq (Idx f ⊕ Idx g))
  | mul f g => letI := idxDecidableEq f; letI := idxDecidableEq g
      inferInstanceAs (DecidableEq (Idx f ⊕ Idx g))
  | inv f => letI := idxDecidableEq f; inferInstanceAs (DecidableEq (Idx f ⊕ Unit))

variable [Field k]

/-- The output row `C` of the system. -/
def rowV : (e : RatExpr k ι) → e.Idx → k
  | const _ => Sum.elim 1 0
  | letter _ => Sum.elim 1 0
  | add f g => Sum.elim (rowV f) (rowV g)
  | mul f _ => Sum.elim (rowV f) 0
  | inv _ => Sum.elim 0 (-1)

/-- The input column `B` of the system. -/
def colV : (e : RatExpr k ι) → e.Idx → k
  | const _ => Sum.elim 0 1
  | letter _ => Sum.elim 0 1
  | add f g => Sum.elim (colV f) (colV g)
  | mul _ g => Sum.elim 0 (colV g)
  | inv _ => Sum.elim 0 1

variable [DecidableEq ι]

/-- The coefficients of the defining pencil `Q` of the system. -/
def pen : (e : RatExpr k ι) → Option ι → Matrix e.Idx e.Idx k
  | const c => fun j => if j = none then fromBlocks 1 (of fun _ _ => -c) 0 1 else 0
  | letter i => fun j => if j = none then 1 else
      if j = some i then fromBlocks 0 (of fun _ _ => -1) 0 0 else 0
  | add f g => fun j => fromBlocks (pen f j) 0 0 (pen g j)
  | mul f g => fun j => fromBlocks (pen f j)
      (if j = none then -vecMulVec (colV f) (rowV g) else 0) 0 (pen g j)
  | inv f => fun j => fromBlocks (pen f j) (if j = none then of fun x _ => colV f x else 0)
      (if j = none then of fun _ y => rowV f y else 0) 0

variable {E : Type*} [DivisionRing E] [Algebra k E] [Fintype ι] (X : ι → E)

/-- The defining pencil of the system, evaluated at the letters `X`. -/
def sysMat (e : RatExpr k ι) : Matrix e.Idx e.Idx E := evalPencil (pen e) X

/-- The output of a solution `z`. -/
def output (e : RatExpr k ι) (z : e.Idx → E) : E := ∑ y, algebraMap k E (rowV e y) * z y

/-- `e` is realized with value `x`: its system is invertible and its solution has output `x`. -/
def Realizes (e : RatExpr k ι) (x : E) : Prop :=
  IsUnit (sysMat X e) ∧ ∃ z, sysMat X e *ᵥ z = constCol (colV e) ∧ output e z = x

end RatExpr

end SkewFields
