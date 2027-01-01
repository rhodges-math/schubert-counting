module

public import SchubertCounting.Paper.CountingCoeffPathWordEncode
public import SchubertCounting.Paper.CountingCoeffPathRowStartValue
public import SchubertCounting.Paper.CountingCoeffPathLegalClosure

/-!
# Linear transitions on guarded path values

A legal word has its ordinary path value. An illegal word has value zero.
Prepending a factor acts on these vectors by a fixed linear map.
-/

@[expose] public section

namespace Counting

open SkewFields FPLinearAlgebra SkewFP Matrix

variable {F : FieldCode} {z : List Bool} {s g h d : ℕ}
  (T : LinSystem (F.K z) (Fin (g + h)) (Fin s) (Fin 1) (Fin 1))
  (w : Fin g → ℤ)

local notation "E" => SeriesField (F.K z) (Fin g) w
local notation "Alphabet" => coeffPathAlphabet h d

/-- The guarded value of a numbered path column. -/
noncomputable def coeffPointColumnPathEval (A : Matrix (Fin s × Fin d) (Fin s × Fin d) E)
    (hd : 0 < d) (p : Word (Fin Alphabet)) : Fin s → E := by
  classical
  exact if coeffPathWordLegal h d p then
    coeffPointWordValue T w A hd p false *ᵥ coeffPointInputVec T w else 0

/-- The guarded value of a numbered path row. -/
noncomputable def coeffPointRowPathEval (A : Matrix (Fin s × Fin d) (Fin s × Fin d) E)
    (hd : 0 < d) (p : Word (Fin Alphabet)) : Fin s → E := by
  classical
  exact if coeffPathWordLegal h d p then
    coeffPointOutputVec T w ᵥ* coeffPointWordValue T w A hd p true else 0

/-- Right multiplication is linear for the left scalar action on rows. -/
def coeffVecMulLeft {R : Type*} [DivisionRing R] {n m : ℕ} (C : Matrix (Fin n) (Fin m) R) :
    (Fin n → R) →ₗ[R] (Fin m → R) where
  toFun u := u ᵥ* C
  map_add' u v := Matrix.add_vecMul C u v
  map_smul' c u := by
    funext i
    change (∑ j, (c * u j) * C j i) = c * ∑ j, u j * C j i
    simp only [Finset.mul_sum, mul_assoc]

/-- Prepending a coefficient factor multiplies column values on the left. -/
noncomputable def coeffPointColumnPathStep (A : Matrix (Fin s × Fin d) (Fin s × Fin d) E)
    (hd : 0 < d) (l : Fin Alphabet × Bool) : (Fin s → E) →ₗ[Eᵐᵒᵖ] (Fin s → E) :=
  if letIdx l < coeffPathTerminal h d then
    mulVecRight (coeffPointFactorValue T w A (letIdx l) hd false) else 0

/-- Prepending a coefficient factor multiplies the reversed row values on the right. -/
noncomputable def coeffPointRowPathStep (A : Matrix (Fin s × Fin d) (Fin s × Fin d) E)
    (hd : 0 < d) (l : Fin Alphabet × Bool) : (Fin s → E) →ₗ[E] (Fin s → E) :=
  if letIdx l < coeffPathTerminal h d then
    coeffVecMulLeft (coeffPointFactorValue T w A (letIdx l) hd true) else 0

end Counting
