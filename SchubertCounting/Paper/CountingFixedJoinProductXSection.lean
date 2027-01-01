module

public import SchubertCounting.Paper.CountingFixedJoinProductYSection

/-! # Exchanging the axes of the exact product pencil -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields
open scoped Kronecker

variable {E : Type} [Field E] {ι κ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {s hX hY : ℕ}

/-- Exchange the two sets of letters and retain the original constant coefficient. -/
def swapProductCoeffs (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E)) :
    Option (κ ⊕ ι) → Matrix (Fin s) (Fin s) (Laur E) :=
  fun l => C ((Equiv.optionCongr (Equiv.sumComm κ ι)) l)

/-- A digit of the first list scales its full effective constant coefficient, including
the terms of the passive second list. -/
noncomputable def productXBitCoeffs (bit : Option ι → Bool)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E)) :
    Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E) :=
  swapProductCoeffs (productYBitCoeffs bit (swapProductCoeffs C))

/-- The output-coordinate exchange identifies the two ways to order the factors. -/
def productSwapIndex (x : JoinPoint ι) (y : JoinPoint κ) :
    ProductJoinIndex hY hX (y, x) ≃ ProductJoinIndex hX hY (x, y) :=
  Equiv.prodComm _ _

omit [Fintype ι] [Fintype κ] in
private theorem productJoinLetter_swap
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint ι) (y : JoinPoint κ)
    (l : Option (κ ⊕ ι)) (a b : ProductJoinIndex hY hX (y, x)) :
    productJoinLetter TY TX eY eX (y, x) l a b =
      productJoinLetter TX TY eX eY (x, y) ((Equiv.optionCongr (Equiv.sumComm κ ι)) l)
        (productSwapIndex x y a) (productSwapIndex x y b) := by
  cases l with
  | none => simp [productJoinLetter, productSwapIndex, Matrix.one_apply]
  | some l =>
    rcases a with ⟨aY, aX⟩
    rcases b with ⟨bY, bX⟩
    cases l <;> simp [productJoinLetter, productSwapIndex, mul_comm]

/-- The Laurent tensor pencil commutes with exchanging its two groups and copy indices. -/
theorem productLaurPencil_swap
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint ι) (y : JoinPoint κ) :
    let e := Equiv.prodCongr (Equiv.refl (Fin s)) (productSwapIndex (hX := hX) (hY := hY) x y)
    (productLaurPencil C TX TY eX eY (x, y)).submatrix e e =
      productLaurPencil (swapProductCoeffs C) TY TX eY eX (y, x) := by
  refine Matrix.ext fun i j => ?_
  let es := Equiv.optionCongr (Equiv.sumComm κ ι)
  change (∑ l, C l i.1 j.1 * MNSeries.C
      (productJoinLetter TX TY eX eY (x, y) l (productSwapIndex x y i.2)
          (productSwapIndex x y j.2))) =
    ∑ l, C (es l) i.1 j.1 * MNSeries.C (productJoinLetter TY TX eY eX (y, x) l i.2 j.2)
  rw [← es.bijective.sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [productJoinLetter_swap TX TY eX eY x y]

/-- The same coordinate exchange identifies the exact inverse outputs. -/
theorem productLaurOutput_swap
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint ι) (y : JoinPoint κ)
    (u v : Fin s → Laur E) (h : IsUnit (productLaurPencil C TX TY eX eY (x, y))) :
    (productLaurOutput C TX TY eX eY u v (x, y)).submatrix (productSwapIndex x y)
        (productSwapIndex x y) =
      productLaurOutput (swapProductCoeffs C) TY TX eY eX u v (y, x) := by
  obtain ⟨A, hA⟩ := h
  let eO := productSwapIndex (hX := hX) (hY := hY) x y
  let eS := Equiv.prodCongr (Equiv.refl (Fin s)) eO
  let B := A.map (Matrix.reindexRingEquiv (Laur E) eS.symm).toMonoidHom
  have hB : B.val = productLaurPencil (swapProductCoeffs C) TY TX eY eX (y, x) := by
    change A.val.submatrix eS eS = _
    rw [hA]
    exact productLaurPencil_swap C TX TY eX eY x y
  have hAi : (productLaurPencil C TX TY eX eY (x, y))⁻¹ = (A⁻¹).val := by
    apply Matrix.inv_eq_left_inv
    rw [← hA, A.inv_mul]
  have hBi : (productLaurPencil (swapProductCoeffs C) TY TX eY eX (y, x))⁻¹ = (B⁻¹).val := by
    apply Matrix.inv_eq_left_inv
    rw [← hB, B.inv_mul]
  unfold productLaurOutput
  rw [hAi, hBi]
  have hu : (repeatRow u).submatrix eO eS = repeatRow u := by
    refine Matrix.ext fun i j => ?_
    simp [repeatRow, eS, eO]
  have hv : (repeatCol v).submatrix eS eO = repeatCol v := by
    refine Matrix.ext fun i j => ?_
    simp [repeatCol, eS, eO]
  rw [← Matrix.submatrix_mul_equiv _ _ eO eS eO, ← Matrix.submatrix_mul_equiv _ _ eO eS eS,
    hu, hv]
  rfl

end Counting.FixedJoin
