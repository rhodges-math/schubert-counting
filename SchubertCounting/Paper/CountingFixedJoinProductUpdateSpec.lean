
module

public import SchubertCounting.Paper.CountingFixedJoinProductReadSpecCode

/-! # Repacking the exact typed readback of each digit -/

@[expose] public section

namespace Counting.FixedJoin

open FPLinearAlgebra LinearProgramming Matrix

variable (F : FieldCode)
variable {z : List Bool} {l r hX hY N : ℕ}

/-- View the output as indexed first by the active letter copies and degree,
with a matrix of passive entries at each position. -/
def ordinalFirstOutput (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N)
    (x : JoinPoint (Fin l)) (y : JoinPoint (Fin r)) :
    Matrix (Fin (x.size hX) × Fin N) (Fin (x.size hX))
      (Matrix (Fin (y.size hY)) (Fin (y.size hY)) (F.K z)) :=
  fun i j u v => S (x, y) ((x.finIndex hX i.1, y.finIndex hY u), i.2)
    (x.finIndex hX j, y.finIndex hY v)

/-- Slice the output at one pair of first-factor indices. -/
def ordinalSecondOutput (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N)
    (x : JoinPoint (Fin l)) (y : JoinPoint (Fin r)) (i j : Fin (x.size hX)) :
    Matrix (Fin (y.size hY) × Fin N) (Fin (y.size hY)) (Matrix (Fin 1) (Fin 1) (F.K z)) :=
  fun a c _ _ => S (x, y) ((x.finIndex hX i, y.finIndex hY a.1), a.2)
    (x.finIndex hX j, y.finIndex hY c)

/-- If every read of the first-list solve gives the window of the outputs `O`, the coded update is
the code of `O`. -/
theorem firstProductUpdateS_of_reads
    (S O : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N) (X bits : List Bool)
    (eX : Fin hX) (eY : Fin hY) (b : ℕ)
    (hRead : ∀ (x : JoinPoint (Fin l)) (y : JoinPoint (Fin r)),
      firstProductJoinReadS F z (productTablesCode F S) X bits
          (productShapeOf (l := l) (r := r) eX eY)
        x.codeIndex y.codeIndex N b = blockedJoinWindowCode F (ordinalFirstOutput F O x y)) :
    firstProductUpdateS F z (productTablesCode F S) X bits (productShapeOf (l := l) (r := r) eX eY)
      N b = productTablesCode F O := by
  unfold firstProductUpdateS
  refine writeProductPointsS_enc F O eX eY _ fun x y => ?_
  unfold firstProductPointS
  refine writeProductPointS_enc F O eX eY x y _ fun i j a c t => ?_
  simp only [productShapeOf, joinPointSizeS_eq]
  have h := congrArg (fun A => F.ent z A (x.size hX * y.size hY)
    ((i.val * N + t.val) * y.size hY + a.val) (j.val * y.size hY + c.val)) (hRead x y)
  exact h.trans (blockedJoinWindowCode_entry F (ordinalFirstOutput F O x y) i j t a c)


private theorem blockedJoinWindowCode_size {q g : ℕ}
    (O : Matrix (Fin q × Fin N) (Fin q) (Matrix (Fin g) (Fin g) (F.K z))) :
    (blockedJoinWindowCode F O).length = ((q * N) * g) * (q * g) * F.w z := by
  simp [blockedJoinWindowCode, congruenceMatrixCode]

private theorem secondProductPointSolutionsS_slot
    (S O : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N)
    (Y bits : List Bool) (eX : Fin hX) (eY : Fin hY) (b : ℕ)
    (x : JoinPoint (Fin l)) (y : JoinPoint (Fin r)) (i j : Fin (x.size hX))
    (hRead : secondProductJoinReadS F z (productTablesCode F S) Y bits
        (productShapeOf (l := l) (r := r) eX eY)
      x.codeIndex y.codeIndex N b i.val j.val =
          blockedJoinWindowCode F (ordinalSecondOutput F O x y i j)) :
    let d := productShapeOf (l := l) (r := r) eX eY
    let W := secondProductPointSolutionsS F z (productTablesCode F S) Y bits d x.codeIndex
        y.codeIndex N b
    coeffTableSlotS F z W (y.size hY) (y.size hY) N (i.val * x.size hX + j.val) =
      blockedJoinWindowCode F (ordinalSecondOutput F O x y i j) := by
  intro d W
  have hj := FieldCode.div_mod_pos (a := i.val) j.isLt
  have hi := mul_add_lt i.isLt j.isLt
  unfold coeffTableSlotS W secondProductPointSolutionsS
  simp only [d, productShapeOf, joinPointSizeS_eq]
  rw [blockOf_flatMap (fun _ => length_fitTo _ _) _ _ hi, hj.1, hj.2]
  exact (congrArg (fitTo (coeffTableWidth F z (y.size hY) (y.size hY) N)) hRead).trans
    (fitTo_of_length (by simp only [blockedJoinWindowCode_size, Nat.mul_one, coeffTableWidth]))


/-- If every read of the second-list solve gives the window of the outputs `O`, the coded update is
the code of `O`. -/
theorem secondProductUpdateS_of_reads
    (S O : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N) (Y bits : List Bool)
    (eX : Fin hX) (eY : Fin hY) (b : ℕ)
    (hRead : ∀ (x : JoinPoint (Fin l)) (y : JoinPoint (Fin r)) (i j : Fin (x.size hX)),
      secondProductJoinReadS F z (productTablesCode F S) Y bits
          (productShapeOf (l := l) (r := r) eX eY)
        x.codeIndex y.codeIndex N b i.val j.val =
            blockedJoinWindowCode F (ordinalSecondOutput F O x y i j)) :
    secondProductUpdateS F z (productTablesCode F S) Y bits (productShapeOf (l := l) (r := r) eX eY)
      N b = productTablesCode F O := by
  unfold secondProductUpdateS
  refine writeProductPointsS_enc F O eX eY _ fun x y => ?_
  unfold secondProductPointS
  refine writeProductPointS_enc F O eX eY x y _ fun i j a c t => ?_
  simp only [productShapeOf, joinPointSizeS_eq]
  have h := congrArg (fun A => F.ent z A (y.size hY) (a.val * N + t.val) c.val)
    (secondProductPointSolutionsS_slot F S O Y bits eX eY b x y i j (hRead x y i j))
  refine h.trans ?_
  simpa only [Nat.mul_one, Fin.val_zero, Nat.add_zero, ordinalSecondOutput] using
    blockedJoinWindowCode_entry F (ordinalSecondOutput F O x y i j) a c t (0 : Fin 1) 0

end Counting.FixedJoin
