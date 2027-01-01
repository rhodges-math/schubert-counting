module

public import SchubertCounting.Paper.CountingExamples
public import SchubertCounting.Paper.CountingLabelSpace
public import SchubertCounting.Paper.CountingResidueLabelExponent

/-! # The cancelled minor in the four-by-four incidence example -/

@[expose] public section

namespace Counting

open Matrix

variable {K : Type*} [Field K]

/-- The lower position `11` of a `4 × 4` matrix. -/
abbrev p11 : LowerPos 4 := LowerPos.mk 0 0 (by decide)
/-- The lower position `21` of a `4 × 4` matrix. -/
abbrev p21 : LowerPos 4 := LowerPos.mk 1 0 (by decide)
/-- The lower position `22` of a `4 × 4` matrix. -/
abbrev p22 : LowerPos 4 := LowerPos.mk 1 1 (by decide)
/-- The lower position `31` of a `4 × 4` matrix. -/
abbrev p31 : LowerPos 4 := LowerPos.mk 2 0 (by decide)
/-- The lower position `32` of a `4 × 4` matrix. -/
abbrev p32 : LowerPos 4 := LowerPos.mk 2 1 (by decide)
/-- The lower position `33` of a `4 × 4` matrix. -/
abbrev p33 : LowerPos 4 := LowerPos.mk 2 2 (by decide)
/-- The lower position `41` of a `4 × 4` matrix. -/
abbrev p41 : LowerPos 4 := LowerPos.mk 3 0 (by decide)
/-- The lower position `42` of a `4 × 4` matrix. -/
abbrev p42 : LowerPos 4 := LowerPos.mk 3 1 (by decide)
/-- The lower position `43` of a `4 × 4` matrix. -/
abbrev p43 : LowerPos 4 := LowerPos.mk 3 2 (by decide)

/-- The allowed position `42` of the second example. -/
abbrev c42 : AllowedPos ex2Z := ⟨p42, by decide⟩
/-- The allowed position `43` of the second example. -/
abbrev c43 : AllowedPos ex2Z := ⟨p43, by decide⟩

/-- The minor on rows `41,42` and stabilizer columns `42,43`. -/
def ex2CancelledMinor (x y₁ y₂ y₃ : K) : Matrix (Fin 2) (Fin 2) K :=
  (paramMatrix ex2A ex2A' ex2Z ![x, y₁, y₂, y₃]).submatrix ![p41, p42] ![c42, c43]

private theorem ex2_shearInv_right (q : ℕ → K) :
    shearXInv ex2A' ex2Z q = shear 1 0 (-q 2) * shear 2 1 (-q 1) * shear 1 0 (-q 0) := by
  have hw : insertionWord ex2A' = [(0 : Fin 3), 1, 0, 2, 1] := by decide
  have hs : scanChoices ex2A' ex2Z = [false, false, false, true, true] := by decide
  rw [shearXInv, hw, hs]
  simp only [shearListInv, one_mul, zero_add, Nat.reduceAdd]
  rfl

/-- The displayed two-by-two matrix is the minor of the incidence pencil itself. -/
theorem ex2CancelledMinor_eq (x y₁ y₂ y₃ : K) :
    ex2CancelledMinor x y₁ y₂ y₃ = !![-(y₁ + y₃), y₁ * y₂; 1, -y₂] := by
  unfold ex2CancelledMinor paramMatrix
  rw [shearX_ex2a, ex2_shearInv_right]
  change (spaceMap (z := ex2Z) (shear 1 0 x)
      (shear 1 0 (-y₃) * shear 2 1 (-y₂) * shear 1 0 (-y₁))).submatrix ![p41, p42] ![c42, c43] = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spaceMap, Matrix.submatrix_apply, shear, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.single_apply, Matrix.one_apply]
  ring

/-- Two equal monomials with opposite coefficients cancel in the minor. -/
theorem ex2CancelledMinor_det (x y₁ y₂ y₃ : K) :
    (ex2CancelledMinor x y₁ y₂ y₃).det = y₁ * y₂ + y₃ * y₂ - y₁ * y₂ ∧
      (ex2CancelledMinor x y₁ y₂ y₃).det = y₂ * y₃ := by
  rw [ex2CancelledMinor_eq, (ex2_minor y₁ y₂ y₃).1]
  exact ⟨by ring, rfl⟩

/-- Orders specified by the four exponent rows of the example, in chart order. -/
def ex2CancellationValues {b : ℕ} (ω : LowerPos 4 → Fin b → ℚ) : Fin 4 → Fin b → ℚ :=
  ![ω p21 - ω p11, ω p31 - ω p32, ω p32 - ω p33,
    (ω p31 - ω p32) - (ω p32 - ω p33) + ω p42 - ω p43]

/-- The three strict Monge comparisons select the terms displayed in the
solved anchor equations. -/
theorem ex2_cancellation_monge_orders {b : ℕ} {ω : LowerPos 4 → Fin b → ℚ}
    (hω : IsStrictMonge ω) :
    let W := ex2CancellationValues ω
    toLex (W 1) < toLex (W 3) ∧
      toLex (ω p21) < toLex (W 1 + ω p22) ∧
      toLex (W 1 + ω p42) < toLex (ω p41) := by
  intro W
  have h₁ : toLex (ω p32 + ω p43) < toLex (ω p33 + ω p42) := ex2_monge hω
  have h₂ : toLex (ω p21 + ω p32) < toLex (ω p22 + ω p31) :=
    hω 1 0 2 1 (by decide) le_rfl (by decide)
  have h₃ : toLex (ω p31 + ω p42) < toLex (ω p32 + ω p41) :=
    hω 2 0 3 1 (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · apply sub_pos.mp
    calc
      0 < toLex (ω p33 + ω p42) - toLex (ω p32 + ω p43) := sub_pos.mpr h₁
      _ = toLex (W 3) - toLex (W 1) := by
        change ((toLex (ω p33) + toLex (ω p42)) - (toLex (ω p32) + toLex (ω p43))) =
          (toLex (ω p31) - toLex (ω p32)) - (toLex (ω p32) - toLex (ω p33)) +
            toLex (ω p42) - toLex (ω p43) - (toLex (ω p31) - toLex (ω p32))
        abel
  · apply sub_pos.mp
    calc
      0 < toLex (ω p22 + ω p31) - toLex (ω p21 + ω p32) := sub_pos.mpr h₂
      _ = toLex (W 1 + ω p22) - toLex (ω p21) := by
        change toLex (ω p22) + toLex (ω p31) - (toLex (ω p21) + toLex (ω p32)) =
          toLex (ω p31) - toLex (ω p32) + toLex (ω p22) - toLex (ω p21)
        abel
  · apply sub_pos.mp
    calc
      0 < toLex (ω p32 + ω p41) - toLex (ω p31 + ω p42) := sub_pos.mpr h₃
      _ = toLex (ω p41) - toLex (W 1 + ω p42) := by
        change toLex (ω p32) + toLex (ω p41) - (toLex (ω p31) + toLex (ω p42)) =
          toLex (ω p41) - (toLex (ω p31) - toLex (ω p32) + toLex (ω p42))
        abel

end Counting
