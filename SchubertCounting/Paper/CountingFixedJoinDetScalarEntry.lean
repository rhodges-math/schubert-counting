module

public import SchubertCounting.Paper.CountingFixedJoinScalarProfile

/-! # Reading an inverse entry with two basis vectors -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E D ι : Type} [Field E] [DivisionRing D] [Algebra E D]
  [LinearOrder ι] [WellFoundedLT ι] {s : ℕ}

local notation "G" => MNSeries (CostGroup ι 0) D
local notation "constEndpoint" => (mapL (algebraMap E D) ∘ (MNSeries.C : E →+* Laur E))

/-- The query with coordinate row and column reads the corresponding generic inverse entry. -/
theorem genericScalarOutput_basis (J : (Matrix (Fin s) (Fin s) (Laur G))ˣ) (p q : Fin s) :
    genericScalarOutput J (constEndpoint ∘ Pi.single p 1) (constEndpoint ∘ Pi.single q 1) =
      (J⁻¹).val p q := by
  have hMap (i t : Fin s) :
      mapL (MNSeries.C : D →+* G) (constEndpoint (Pi.single (M := fun _ : Fin s => E) i 1 t)) =
        Pi.single (M := fun _ : Fin s => Laur G) i 1 t := by
    by_cases h : t = i
    · subst t
      simp [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne h]
  dsimp only [Function.comp_apply] at hMap
  simp only [genericScalarOutput, Matrix.mul_apply, Matrix.map_apply, replicateRow_apply,
    replicateCol_apply, Function.comp_apply]
  rw [Fintype.sum_eq_single q (fun i hi => by rw [hMap, Pi.single_eq_of_ne hi, mul_zero]),
    hMap, Pi.single_eq_same, mul_one,
    Fintype.sum_eq_single p (fun i hi => by rw [hMap, Pi.single_eq_of_ne hi, zero_mul]),
    hMap, Pi.single_eq_same, one_mul]

/-- The same scalar readback holds for any right inverse of the generic square. -/
theorem genericScalarOutput_basis_of_mul_eq_one
    (J : (Matrix (Fin s) (Fin s) (Laur G))ˣ) (p q : Fin s)
    (I : Matrix (Fin s) (Fin s) (Laur G)) (hI : J.val * I = 1) :
    genericScalarOutput J (constEndpoint ∘ Pi.single p 1) (constEndpoint ∘ Pi.single q 1) =
      I p q := by
  have hi : (J⁻¹).val = I := calc
    (J⁻¹).val = (J⁻¹).val * (J.val * I) := by rw [hI, Matrix.mul_one]
    _ = I := by rw [← Matrix.mul_assoc, J.inv_mul, Matrix.one_mul]
  rw [genericScalarOutput_basis, hi]

end Counting.FixedJoin
