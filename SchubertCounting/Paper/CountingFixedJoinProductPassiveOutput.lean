module

public import SchubertCounting.Paper.CountingFixedJoinProductXPassive

/-! # Exact passive affine output and integrality for the product table -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E : Type} [Field E] {ι κ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {s hX hY : ℕ}

/-- The passive tensor evaluation applied to the repeated affine endpoints gives exactly
the product output in the table's copy order. -/
theorem productLaurOutput_passiveTensor
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint ι) (y : JoinPoint κ) (u v : Fin s → Laur E)
    (A : (Matrix ((Fin s × x.Index hX) × Fin (y.size hY))
      ((Fin s × x.Index hX) × Fin (y.size hY)) (Laur E))ˣ)
    (hA : A.val = letterTensorLaur (RingHom.id E) (passiveXCoeffs C (joinPointTuple TX eX x))
      (fun l => (joinPointTuple TY eY y l).submatrix (y.finIndex hY) (y.finIndex hY)))
    (hProd : IsUnit (productLaurPencil C TX TY eX eY (x, y))) :
    let f := Equiv.prodCongr (Equiv.refl (x.Index hX)) (y.finIndex hY)
    rankKronR (h := y.size hY) (repeatRow (α := x.Index hX) u) * (A⁻¹).val *
      rankKronR (h := y.size hY) (repeatCol (α := x.Index hX) v) =
      (productLaurOutput C TX TY eX eY u v (x, y)).submatrix f f := by
  obtain ⟨P, hP⟩ := hProd
  let f := Equiv.prodCongr (Equiv.refl (x.Index hX)) (y.finIndex hY)
  let e := (Equiv.prodCongr (Equiv.refl (Fin s × x.Index hX)) (y.finIndex hY)).trans
    (Equiv.prodAssoc (Fin s) (x.Index hX) (y.Index hY))
  have hAP : P.map (Matrix.reindexRingEquiv (Laur E) e.symm).toMonoidHom = A := by
    apply Units.ext
    change P.val.submatrix e e = A.val
    rw [hP, hA]
    exact letterTensorLaur_passiveXCoeffs C TX TY eX eY x y
  have hPi : (productLaurPencil C TX TY eX eY (x, y))⁻¹ = (P⁻¹).val := by
    apply Matrix.inv_eq_left_inv
    rw [← hP, P.inv_mul]
  have hI : (A⁻¹).val = (P⁻¹).val.submatrix e e := by
    rw [← hAP]
    rfl
  have hU : rankKronR (h := y.size hY) (repeatRow (α := x.Index hX) u) =
      (repeatRow u).submatrix f e := by
    refine Matrix.ext fun ⟨a, b⟩ ⟨⟨i, c⟩, d⟩ => ?_
    change (if b = d then (if a = c then u i else 0) else 0) =
      if (a, y.finIndex hY b) = (c, y.finIndex hY d) then u i else 0
    by_cases hab : a = c <;> by_cases hbd : b = d <;> simp [Prod.ext_iff, hab, hbd]
  have hV : rankKronR (h := y.size hY) (repeatCol (α := x.Index hX) v) =
      (repeatCol v).submatrix e f := by
    refine Matrix.ext fun ⟨⟨i, a⟩, b⟩ ⟨c, d⟩ => ?_
    change (if b = d then (if a = c then v i else 0) else 0) =
      if (a, y.finIndex hY b) = (c, y.finIndex hY d) then v i else 0
    by_cases hab : a = c <;> by_cases hbd : b = d <;> simp [Prod.ext_iff, hab, hbd]
  unfold productLaurOutput
  rw [hPi, hU, hV, hI, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

end Counting.FixedJoin
