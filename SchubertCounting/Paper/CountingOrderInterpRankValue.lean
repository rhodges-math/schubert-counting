module

public import SchubertCounting.Paper.CountingOrderInterpRankPad
public import SchubertCounting.Paper.CountingOrderInterpPackedRank
public import SchubertCounting.Paper.CountingOrderInterpBorderRank

/-! # Coded rank of the value of a full positive-letter system -/

@[expose] public section

namespace Counting.FPNormRank

open Matrix SkewFields SkewFP FPLinearAlgebra

variable {F : FieldCode} {z : List Bool} {g h m p q : ℕ}

local notation "E" => TwoGroupField (F.K z) (Fin g) (Fin h)
local notation "φ" => (TwoGroupField.const : F.K z →+* E)

variable (sys : LinSystem (F.K z) (Fin (g + h)) (Fin m) (Fin q) (Fin p))

/-- Evaluate the positive letter slots of the state matrix in the two-group division ring. -/
noncomputable def samplePositiveSquare : Matrix (Fin m) (Fin m) E :=
  evalDivisionPencil φ (fun i => i.elim sys.Q₀ (fun t => sys.Qℓ (finSumFinEquiv t, true)))
    TwoGroupField.letter

private def samplePositiveBorder :
    Option (Fin g ⊕ Fin h) → Matrix (Fin m ⊕ Fin p) (Fin m ⊕ Fin q) (F.K z) :=
  fun i => i.elim sys.bord₀ (fun t => sys.bordℓ (finSumFinEquiv t, true))

private def samplePositiveSlot (i : Option (Fin g ⊕ Fin h)) : ℕ :=
  i.elim 0 (fun t => letIdx (finSumFinEquiv t, true) + 1)

private theorem samplePositiveBordAt (l : Option (Fin g ⊕ Fin h)) (i j : ℕ) :
    bordAt F z sys (samplePositiveSlot l) i j =
      if h : i < m + p ∧ j < m + q then
        samplePositiveBorder sys l (finSumFinEquiv.symm ⟨i, h.1⟩) (finSumFinEquiv.symm ⟨j, h.2⟩)
      else 0 := by
  unfold bordAt
  by_cases hij : i < m + p ∧ j < m + q
  · simp only [dite_eq_left hij]
    cases l with
    | none => rfl
    | some t =>
        simp only [samplePositiveSlot, Option.elim_some, Nat.succ_ne_zero, ite_false,
          Nat.add_sub_cancel, dite_eq_left (letIdx_lt _), letOf_letIdx, samplePositiveBorder]
  · simp only [dite_eq_right hij]

private theorem sampleRankPositivePencil_form :
    sampleRankPositivePencil F sys = fun l =>
      sampleRankPad
          ((samplePositiveBorder sys l).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) := by
  funext l
  refine Matrix.ext fun i j => ?_
  have hRead : sampleRankPositivePencil F sys l i j =
      bordAt F z sys (samplePositiveSlot l) i.val j.val := by
    cases l with
    | none => rfl
    | some t =>
        cases t <;>
          simp [sampleRankPositivePencil, samplePositiveSlot, letIdx]
  rw [hRead, samplePositiveBordAt]
  rfl

private theorem sampleRankPad_eval {k₀ D : Type*} [DivisionRing k₀] [DivisionRing D]
    {m n N : ℕ} (φ₀ : k₀ →+* D) (X : Fin g ⊕ Fin h → D)
    (C : Option (Fin g ⊕ Fin h) → Matrix (Fin m) (Fin n) k₀) :
    evalDivisionPencil φ₀ (fun l => sampleRankPad (N := N) (C l)) X =
      sampleRankPad (N := N) (evalDivisionPencil φ₀ C X) := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i.val < m ∧ j.val < n <;> simp [evalDivisionPencil, sampleRankPad, h]

private theorem samplePositiveBorder_eval :
    evalDivisionPencil φ (samplePositiveBorder sys) TwoGroupField.letter =
      fromBlocks (samplePositiveSquare sys) (-(sys.B.map φ)) (sys.C.map φ) 0 := by
  refine Matrix.ext ?_
  rintro (i | i) (j | j) <;>
    simp [evalDivisionPencil, samplePositiveBorder, samplePositiveSquare, LinSystem.bord₀,
      LinSystem.bordℓ]

/-- The padded two-group rank equals the state dimension plus the rank of the scalar outputs. -/
theorem sampleRankPositivePencil_rank {Qi : Matrix (Fin m) (Fin m) E}
    (h₁ : samplePositiveSquare sys * Qi = 1) (h₂ : Qi * samplePositiveSquare sys = 1) :
    rightRank (evalDivisionPencil φ (sampleRankPositivePencil F sys) TwoGroupField.letter) =
      m + rightRank (sys.C.map φ * Qi * sys.B.map φ) := by
  rw [sampleRankPositivePencil_form, sampleRankPad_eval, sampleRankPad_rank _ (le_max_left _ _)
    (le_max_right _ _)]
  change rightRank ((evalDivisionPencil φ (samplePositiveBorder sys) TwoGroupField.letter)
    |>.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) = _
  rw [rightRank_submatrix_equiv, samplePositiveBorder_eval, sampleBorder_rank h₁ h₂]

end Counting.FPNormRank
