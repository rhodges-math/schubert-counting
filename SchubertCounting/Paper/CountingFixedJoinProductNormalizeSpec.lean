
module

public import SchubertCounting.Paper.CountingFixedJoinProductTableSpec

/-! # Uniform precision changes on the encoded product windows -/

@[expose] public section

namespace Counting.FixedJoin

open FPLinearAlgebra LinearProgramming Matrix

variable (F : FieldCode)
variable {z : List Bool} {l r hX hY N M : ℕ}

private theorem double_paddedProductWindow
    (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N)
    (p : JoinPoint (Fin l) × JoinPoint (Fin r)) :
    doubleCoeffWindow (paddedProductWindow F S p) =
      paddedProductWindow F (fun q => doubleCoeffWindow (S q)) p := by
  refine Matrix.ext fun i j => ?_
  unfold doubleCoeffWindow paddedProductWindow
  simp only [Matrix.of_apply]
  split_ifs <;> rfl

private theorem drop_paddedProductWindow
    (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N)
    (p : JoinPoint (Fin l) × JoinPoint (Fin r)) (d : ℕ) :
    dropCoeffWindow (M := M) d (paddedProductWindow F S p) =
      paddedProductWindow F (fun q => dropCoeffWindow (M := M) d (S q)) p := by
  refine Matrix.ext fun i j => ?_
  unfold dropCoeffWindow paddedProductWindow
  simp only [Matrix.of_apply]
  split_ifs <;> rfl

/-- Doubling packed precision is exactly the entrywise doubling of all product windows. -/
theorem doubleProductTablesCode_eq
    (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N) (eX : Fin hX) (eY : Fin hY) :
    let d := productShapeOf (l := l) (r := r) eX eY
    doubleCoeffTablesS F z (productTablesCode F S) d.capacity d.capacity N d.points =
      productTablesCode F (fun p => doubleCoeffWindow (S p)) := by
  intro d
  unfold productTablesCode
  change doubleCoeffTablesS F z _ ((hX + hX) * (hY + hY)) ((hX + hX) * (hY + hY))
    N ((l + 2) * (r + 2)) = _
  rw [doubleCoeffTablesS_enc]
  congr 1
  funext p
  exact double_paddedProductWindow F S _

/-- Shifting packed precision is exactly the common shift at every product point. -/
theorem dropProductTablesCode_eq
    (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N) (eX : Fin hX)
    (eY : Fin hY) (shift : ℕ) :
    let d := productShapeOf (l := l) (r := r) eX eY
    dropCoeffTablesS F z (productTablesCode F S) d.capacity d.capacity N M d.points shift =
      productTablesCode F (fun p => dropCoeffWindow (M := M) shift (S p)) := by
  intro d
  unfold productTablesCode
  change dropCoeffTablesS F z _ ((hX + hX) * (hY + hY)) ((hX + hX) * (hY + hY))
    N M ((l + 2) * (r + 2)) shift = _
  rw [dropCoeffTablesS_enc]
  congr 1
  funext p
  exact drop_paddedProductWindow F S _ shift


/-- The base scan and exact signed order change agree with the typed normalization. -/
theorem normalizeProductTablesCode_eq
    (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N) (eX : Fin hX) (eY : Fin hY)
    (t : Fin N) (hFirst : ∃ i j, S (.base, .base) (i, t) j ≠ 0)
    (hZero : ∀ (s : Fin N), s < t → ∀ i j, S (.base, .base) (i, s) j = 0)
    (U b correction : ℕ) (a : ℤ) :
    let d := productShapeOf (l := l) (r := r) eX eY
    normalizeCoeffTablesS F z (productTablesCode F S) (word U a)
      d.capacity d.capacity N M d.points 0 b correction =
      [true] ++ word U (a + (t.val : ℤ) - 2 * (b : ℤ) + correction) ++
        productTablesCode F (fun p => dropCoeffWindow (M := M) t.val (S p)) := by
  intro d
  have h1 := paddedProductWindow_nonzero F S (.base, .base) t hFirst
  have h0 : ∀ (s : Fin N), s < t → ∀ i j, paddedProductWindow F S (.base, .base) (i, s) j = 0 :=
    fun s hs => paddedProductWindow_zero_at F S (.base, .base) s (hZero s hs)
  unfold normalizeCoeffTablesS
  dsimp only [d, productShapeOf, ProductJoinCodeShape.capacity, ProductJoinCodeShape.points]
  rw [productTablesCode_base, coeffWindowLeadS_enc F _ t h1 h0, ite_eq_left t.isLt,
    length_word, wadd_word, wsub_word, wadd_word]
  exact congrArg ([true] ++ word U (a + (t.val : ℤ) - 2 * (b : ℤ) + correction) ++ ·)
    (dropProductTablesCode_eq (M := M) F S eX eY t.val)

end Counting.FixedJoin
