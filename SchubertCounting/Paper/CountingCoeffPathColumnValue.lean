module

public import SchubertCounting.Paper.CountingCoeffPathPointFactorValue
public import SchubertCounting.Paper.CountingCoeffPathInputValue
public import SchubertCounting.Paper.CountingCoeffPathOutputSelectSpec
public import SchubertCounting.Paper.CountingCoeffPathWordValue

/-!
# Exact value of a coded path column

The padded product multiplies the factors in word order. Evaluating its single
input port gives the product with the original input vector.
-/

@[expose] public section

namespace Counting

open SkewFields FPLinearAlgebra FPNormRank SkewFP LeadingCode Matrix

variable {F : FieldCode} {z : List Bool} {s g h d alphabet depth : ℕ}
  (S : LinSystem (F.K z) (Fin (g + h)) (Fin s) (Fin 1) (Fin 1))
  (Y : Fin h → Matrix (Fin d) (Fin d) (F.K z)) (w : Fin g → ℤ)

local notation "E" => SeriesField (F.K z) (Fin g) w

/-- The product of the factor values in a word and orientation. -/
noncomputable def coeffPointWordValue (A : Matrix (Fin s × Fin d) (Fin s × Fin d) E)
    (hd : 0 < d) (word : Word (Fin alphabet)) (reverse : Bool) : Matrix (Fin s) (Fin s) E :=
  ((if reverse then word.reverse else word).map
    fun l => coeffPointFactorValue S w A (letIdx l) hd reverse).prod

/-- The input vector evaluated over the first group. -/
noncomputable def coeffPointInputVec : Fin s → E := fun i => algebraMap (F.K z) E (S.B i 0)

end Counting
