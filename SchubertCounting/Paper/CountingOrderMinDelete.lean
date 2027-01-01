module

public import SchubertCounting.Paper.CountingOrderMinJacobi
public import SchubertCounting.Paper.CountingScalarBlocksDefs
public import SchubertCounting.Paper.CountingFixedJoinScalarOrdinaryModel

/-!
# One deletion step for the evaluated pencil

Deleting row `c` and column `r` of every coefficient matrix of a pencil `A` of size `t + 1`
gives a pencil whose evaluation `A(π^α Z)` is `A_α(X, Y)` with block row `c` and block column
`r` deleted. When `A_α(X, Y)` is invertible and its inverse block `f_α(X, Y)` at `(r, c)` has an
invertible initial matrix at its minimum entry order `d`, the smaller evaluation is invertible and
`h⁻² ord_π det A_α(X, Y) = h⁻² ord_π det Â - d`.

* `deletePencil`: the pencil with row `c` and column `r` deleted.
* `scalarOrdinarySquare_delete`: its evaluation is the evaluation of `A` with block row `c` and
  block column `r` deleted.
* `detOrder_deletePencil`: the determinant orders differ by `h² d`.
-/

@[expose] public section

namespace Counting.OrderMin

open Matrix SkewFields FixedJoin ScalarBlocks

noncomputable section

variable {k : Type} [Field k] {g r t : ℕ}

/-- **The pencil with row `c` and column `r` deleted** from every coefficient matrix. -/
def deletePencil {ι : Type*} (C : ι → Matrix (Fin (t + 1)) (Fin (t + 1)) k) (c r : Fin (t + 1)) :
    ι → Matrix (Fin t) (Fin t) k :=
  fun l => (C l).submatrix c.succAbove r.succAbove

/-- **Deleting a row and a column of the pencil deletes a block row and a block column** of the
evaluation `A(π^α Z)`. -/
theorem scalarOrdinarySquare_delete (C : Option (Fin g ⊕ Fin r) → Matrix (Fin (t + 1))
    (Fin (t + 1)) k) (cost : Fin g ⊕ Fin r → ℤ) (a b : ℕ) (c r' : Fin (t + 1)) :
    (scalarOrdinarySquare C cost a b).submatrix (fun p => ((c.succAbove p.1.1, p.1.2), p.2))
      (fun q => ((r'.succAbove q.1.1, q.1.2), q.2)) =
      scalarOrdinarySquare (deletePencil C c r') cost a b := by
  refine Matrix.ext fun p q => ?_
  simp only [Matrix.submatrix_apply, scalarOrdinarySquare, twoGroupTensorLaur, letterTensorLaur,
    divisionPencilTensor]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  cases j with
  | none =>
    simp only [firstGroupCoeffsAt, letterTensorLaur, divisionPencilTensor]
    rfl
  | some i =>
    simp only [firstGroupCoeffsAt]
    rfl

private def blockAssoc (n h : ℕ) : (Fin n × Fin h) × Fin h ≃ Fin n × (Fin h × Fin h) :=
  Equiv.prodAssoc _ _ _

private def unitAssoc (h : ℕ) : Fin h × Fin h ≃ (Unit × Fin h) × Fin h :=
  ((Equiv.punitProd (Fin h)).symm.prodCongr (Equiv.refl (Fin h)))

/-- **One deletion step**: if `A_α(X, Y)` is invertible and its
inverse block `f` at `(r, c)` has an invertible initial matrix at order `d`, then deleting row `c`
and column `r` of the pencil gives an invertible evaluation with
`ord_π det Â = ord_π det A_α(X, Y) + h² d`. -/
theorem detOrder_deletePencil {h : ℕ}
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin (t + 1)) (Fin (t + 1)) k)
    (cost : Fin g ⊕ Fin r → ℤ)
    (A : (Matrix ((Fin (t + 1) × Fin h) × Fin h) ((Fin (t + 1) × Fin h) × Fin h)
      (Laur (TensorGenField k (Fin g) (Fin r) h h)))ˣ)
    (hA : A.val = scalarOrdinarySquare C cost h h) (r' c : Fin (t + 1)) {d : ℤ}
    (hd : ExactScalarProfile (invBlock (A⁻¹).val r' c) d) :
    detOrder (scalarOrdinarySquare (deletePencil C c r') cost h h) =
      detOrder (scalarOrdinarySquare C cost h h) + (((h * h : ℕ) : ℤ) * d : ℤ) ∧
    IsUnit (scalarOrdinarySquare (deletePencil C c r') cost h h) := by
  let O := scalarOrdinarySquare C cost h h
  let e := blockAssoc (t + 1) h
  let A₀ := O.submatrix e.symm e.symm
  have hO : IsUnit O := by
    change IsUnit (scalarOrdinarySquare C cost h h)
    rw [← hA]
    exact A.isUnit
  have hA₀ : IsUnit A₀ :=
    (MulEquiv.isUnit_map (Matrix.reindexRingEquiv (Laur (TensorGenField k (Fin g) (Fin r) h h))
      e).toMulEquiv).mpr hO
  have hJ := detOrder_deleteBlock A₀ hA₀ r' c
  have hDel : deleteBlock A₀ c r' =
      (scalarOrdinarySquare (deletePencil C c r') cost h h).submatrix (blockAssoc t h).symm
        (blockAssoc t h).symm := by
    refine Matrix.ext fun p q => ?_
    rw [← scalarOrdinarySquare_delete C cost h h c r']
    rfl
  have hInv : (A⁻¹).val = O⁻¹ := by
    rw [Matrix.coe_units_inv, hA]
  have hBlk : blockAt A₀⁻¹ r' c =
      (invBlock (A⁻¹).val r' c).submatrix (unitAssoc h) (unitAssoc h) := by
    rw [hInv]
    refine Matrix.ext fun x y => ?_
    change (O.submatrix e.symm e.symm)⁻¹ (r', x) (c, y) = _
    rw [Matrix.inv_submatrix_equiv]
    rfl
  have hCard : Fintype.card ((Unit × Fin h) × Fin h) = h * h := by simp
  have hA₀O : detOrder A₀ = detOrder O := detOrder_submatrix_equiv O e.symm
  rw [hDel, detOrder_submatrix_equiv, hBlk, hA₀O,
    detOrder_submatrix_equiv (invBlock (A⁻¹).val r' c) (unitAssoc h)] at hJ
  rw [detOrder_of_exactProfile hd, hCard] at hJ
  refine ⟨hJ, ?_⟩
  by_contra hn
  rw [detOrder_eq_top_iff.mpr hn, eq_comm, WithTop.add_eq_top] at hJ
  rcases hJ with hJ | hJ
  · exact (detOrder_eq_top_iff.mp hJ) hO
  · exact WithTop.coe_ne_top hJ

end

end Counting.OrderMin
