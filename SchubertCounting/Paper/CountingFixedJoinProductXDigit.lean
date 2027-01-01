module

public import SchubertCounting.Paper.CountingFixedJoinProductXPassive

/-! # Digits on the first group with passive Laurent coefficients -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E : Type} [Field E] {ι κ : Type*} [Fintype κ] {s : ℕ}

omit [Fintype κ] in
/-- A first-list digit scales the entire effective constant coefficient. -/
theorem productXBitCoeffs_apply (bit : Option ι → Bool)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E)) (i : Option (ι ⊕ κ)) :
    productXBitCoeffs bit C i =
      piScale ((i.elim (bit none) (Sum.elim (fun l => bit (some l)) (fun _ => bit none))).toNat : ℤ)
          (C i) := by
  cases i with
  | none => rfl
  | some i => cases i <;> rfl

omit [Fintype κ] in
/-- Swapping back after the first-list digit gives the equivalent second-list digit on
the swapped coefficients. -/
theorem swapProductCoeffs_productXBitCoeffs (bit : Option ι → Bool)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E)) :
    swapProductCoeffs (productXBitCoeffs bit C) = productYBitCoeffs bit (swapProductCoeffs C) := by
  funext l
  cases l with
  | none => rfl
  | some l => cases l <;> rfl

/-- At any passive division-ring evaluation, the first-list digit commutes with forming
the coefficients of the active pencil. -/
theorem activeXCoeffs_bit {D : Type} [DivisionRing D] [Algebra E D]
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (Y : κ → D) (bit : Option ι → Bool) :
    activeXCoeffs (productXBitCoeffs bit C) Y =
      fun l => piScale ((bit l).toNat : ℤ) (activeXCoeffs C Y l) := by
  funext l
  refine Matrix.ext fun i j => ?_
  cases l with
  | none =>
    simp only [activeXCoeffs, evalDivisionPencil, Option.map_none, Option.map_some,
      productXBitCoeffs_apply, Option.elim_none, Option.elim_some, Sum.elim_inr, piScale,
          Matrix.of_apply,
      map_mul, mapL_piPow, mul_add, Finset.mul_sum, mul_assoc]
  | some l =>
    simp only [activeXCoeffs, productXBitCoeffs_apply, Option.elim_some, Sum.elim_inl, piScale,
      Matrix.map_apply, Matrix.of_apply, map_mul, mapL_piPow]

end Counting.FixedJoin
