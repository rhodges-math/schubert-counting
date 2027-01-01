module

public import SchubertCounting.Paper.CountingFixedJoinProductScalarGroups

/-! # The finite systems at a normalized scalar state -/

@[expose] public section

namespace Counting.FixedJoin.ProductScalarModel

open Matrix SkewFields

variable {E D S ι κ : Type} [Field E] [DivisionRing D] [Field S] [Algebra E D]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ]
  {s hX hY h N : ℕ}

variable (M : ProductScalarModel E D S ι κ s hX hY h)

local notation "Coeffs" => Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E)
local notation "budget" => (2 * hX * s)

private theorem normalized_table (C : Coeffs) (u v : Fin s → Laur E) (a : ℤ)
    (state : ProductOrderState ι κ E hX hY N) (hs : state.Represents a (M.output C u v)) :
    productLaurentWindows N (M.output C (fun i => piPow (-a) * u i) v) = state.table := by
  rw [hs.2]
  funext p
  exact congrArg (truncColumns N) (productLaurOutput_rowScale (-a) C M.TX M.TY M.eX M.eY u v p)

private theorem normalized_integral (C : Coeffs) (u v : Fin s → Laur E) (a : ℤ)
    (hO : ProductHasOrder (M.output C u v) a) (p : JoinPoint ι × JoinPoint κ) :
    IsIntMat (M.output C (fun i => piPow (-a) * u i) v p) := by
  change IsIntMat (productLaurOutput C M.TX M.TY M.eX M.eY (fun i => piPow (-a) * u i) v p)
  rw [productLaurOutput_rowScale]
  exact hO.1 p

private theorem raw_window (R : Coeffs) (u v : Fin s → Laur E) (a : ℤ)
    (p : JoinPoint ι × JoinPoint κ) :
    piScale (2 * (budget : ℤ)) (M.output R (fun i => piPow (-a) * u i) v p) =
      piScale (2 * (budget : ℤ) - a) (M.output R u v p) := by
  have he := productLaurOutput_rowScale (-a) R M.TX M.TY M.eX M.eY u v p
  rw [show M.output R (fun i => piPow (-a) * u i) v p = _ from he]
  refine Matrix.ext fun i j => ?_
  change piPow (2 * (budget : ℤ)) * (piPow (-a) * M.output R u v p i j) =
    piPow (2 * (budget : ℤ) - a) * M.output R u v p i j
  rw [← mul_assoc, piPow_mul, sub_eq_add_neg]

/-- The first-list system on a represented state is solvable, and every
solution reads the same exact raw Laurent window at its target point. -/
theorem readbackX (C : Coeffs) (u v : Fin s → Laur E) (bit : Option ι → Bool) (a : ℤ)
    (hC : IsUnit (M.square C)) (hO : ProductHasOrder (M.output C u v) a)
    (state : ProductOrderState ι κ E hX hY N) (hs : state.Represents a (M.output C u v)) :
    ∀ p, FixedJoinReadback (xJoinWindows state.table p.2) M.eX budget bit
      (passiveLift (joinPointTuple M.TX M.eX p.1))
      (Matrix.of fun i j => Matrix.of fun a' c => truncColumns N
        (piScale (2 * (budget : ℤ) - a) (M.output (productXBitCoeffs bit C) u v p))
          ((i.1, a'), i.2) (j, c)) := by
  have hSize : 4 * hX * s ≤ 4 * hX * s + 1 := Nat.le_succ _
  intro p
  have hRead := (productXReadbacks_of_splitFullness (N := N) M.split M.constMap M.split_const
    M.Y M.split_pos M.passive le_rfl C M.TX M.TY M.eX M.eY (fun i => piPow (-a) * u i) v bit budget
    M.states_pos M.states_le_budget M.active M.activeSplit le_rfl M.fixed hSize (M.pointUnit C hC)
    (M.normalized_integral C u v a hO)).2 p
  have hTable := M.normalized_table C u v a state hs
  have hRaw := M.raw_window (productXBitCoeffs bit C) u v a p
  rw [← hTable, ← hRaw]
  exact hRead

/-- Each second-list system on a represented state is solvable and gives
the same exact raw Laurent window for every solution. -/
theorem readbackY (C : Coeffs) (u v : Fin s → Laur E) (bit : Option κ → Bool) (a : ℤ)
    (hC : IsUnit (M.square C)) (hO : ProductHasOrder (M.output C u v) a)
    (state : ProductOrderState ι κ E hX hY N) (hs : state.Represents a (M.output C u v)) :
    ∀ p i j, FixedJoinReadback (yJoinWindows state.table p.1 i j) M.eY budget bit
      (joinPointTuple M.TY M.eY p.2)
      (Matrix.of fun a' c => truncColumns N
        (piScale (2 * (budget : ℤ) - a) (M.output (productYBitCoeffs bit C) u v p))
          ((i, a'.1), a'.2) (j, c)) := by
  have hSize : budget + 1 ≤ 4 * hX * s + 1 := by simp only [Nat.mul_assoc]; omega
  intro p i j
  have hRead := (productYReadbacks_of_fixedFullness (N := N) C M.TX M.TY M.eX M.eY
    (fun i => piPow (-a) * u i) v M.fixed M.states_pos hSize bit budget le_rfl (M.pointUnit C hC)
    (M.normalized_integral C u v a hO)).2 p i j
  have hTable := M.normalized_table C u v a state hs
  have hRaw := M.raw_window (productYBitCoeffs bit C) u v a p
  rw [← hTable, ← hRaw]
  exact hRead

end Counting.FixedJoin.ProductScalarModel
