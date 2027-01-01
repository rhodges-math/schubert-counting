module

public import SchubertCounting.Paper.CountingFixedJoinWitnessDual
public import SchubertCounting.Paper.CountingFixedJoinReadback

/-! # Evaluating the selected-minor systems over a passive division ring -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E D : Type*} [DivisionRing E] [DivisionRing D] {ι m n r p q : Type*} [Fintype ι]

/-- The right-witness affine denominator evaluates to the corresponding bordered solve
over a passive division ring. -/
theorem evalDivisionPencil_minorWitnessCoeffs (φ : E →+* D) (Y : ι → D)
    (C : Option ι → Matrix m m (Laur E)) (A : Option ι → Matrix n n (Laur E))
    (V : Matrix m r (Laur E)) (R : Matrix r m (Laur E)) (S : Matrix r n (Laur E)) :
    evalDivisionPencil (mapL φ) (minorWitnessCoeffs C A V R S) (fun l => MNSeries.C (Y l)) =
      minorWitnessSquare (evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l)))
        (evalDivisionPencil (mapL φ) A (fun l => MNSeries.C (Y l)))
        (V.map (mapL φ)) (R.map (mapL φ)) (S.map (mapL φ)) := by
  refine Matrix.ext fun i j => ?_
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [minorWitnessCoeffs, minorWitnessSquare, borderPencil, evalDivisionPencil]

/-- The left-witness affine denominator evaluates with the two solves in the dual order. -/
theorem evalDivisionPencil_leftWitnessCoeffs (φ : E →+* D) (Y : ι → D)
    (C : Option ι → Matrix m m (Laur E)) (A : Option ι → Matrix n n (Laur E))
    (V : Matrix r m (Laur E)) (R : Matrix m r (Laur E)) (S : Matrix n r (Laur E)) :
    evalDivisionPencil (mapL φ) (leftMinorWitnessCoeffs C A V R S) (fun l => MNSeries.C (Y l)) =
      leftMinorWitnessSquare (evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l)))
        (evalDivisionPencil (mapL φ) A (fun l => MNSeries.C (Y l)))
        (V.map (mapL φ)) (R.map (mapL φ)) (S.map (mapL φ)) := by
  refine Matrix.ext fun i j => ?_
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [leftMinorWitnessCoeffs, leftMinorWitnessSquare, borderPencil, evalDivisionPencil]

omit [Fintype ι] in
/-- The row selector is copied unchanged by extension of the coefficient ring. -/
theorem rowPick_map [DecidableEq m] (φ : E →+* D) (I : r → m) :
    (rowPick I : Matrix r m E).map φ = rowPick I := by
  refine Matrix.ext fun i j => ?_
  by_cases h : I i = j <;> simp [rowPick, h]

omit [Fintype ι] in
/-- Applying a coefficient-ring map to repeated row vectors applies it entrywise. -/
theorem repeatRow_map [DecidableEq m] (φ : E →+* D) {s : ℕ} (u : Fin s → E) :
    (repeatRow (α := m) u).map φ = repeatRow (φ ∘ u) := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j.2 <;> simp [repeatRow, h]

omit [Fintype ι] in
/-- Applying a coefficient-ring map to repeated column vectors applies it entrywise. -/
theorem repeatCol_map [DecidableEq m] (φ : E →+* D) {s : ℕ} (v : Fin s → E) :
    (repeatCol (α := m) v).map φ = repeatCol (φ ∘ v) := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i.2 = j <;> simp [repeatCol, h]

omit [Fintype ι] in
/-- The witness input commutes with a ring homomorphism applied entrywise. -/
theorem minorWitnessInput_map (φ : E →+* D) (W : Matrix n q E) :
    (minorWitnessCols (m := m) (r := r) W).map φ = minorWitnessCols (W.map φ) := by
  refine Matrix.ext fun i j => ?_
  rcases i with (i | i) | i <;> simp [minorWitnessCols]

omit [Fintype ι] in
/-- The witness readback commutes with a ring homomorphism applied entrywise. -/
theorem minorWitnessRead_map (φ : E →+* D) (K : Matrix p r E) :
    (minorWitnessRead (m := m) (n := n) K).map φ = minorWitnessRead (K.map φ) := by
  refine Matrix.ext fun i j => ?_
  rcases j with (j | j) | j <;> simp [minorWitnessRead]

omit [Fintype ι] in
/-- The left witness input commutes with a ring homomorphism applied entrywise. -/
theorem leftMinorWitnessInput_map (φ : E →+* D) (W : Matrix p n E) :
    (leftMinorWitnessRows (m := m) (r := r) W).map φ = leftMinorWitnessRows (W.map φ) := by
  refine Matrix.ext fun i j => ?_
  rcases j with (j | j) | j <;> simp [leftMinorWitnessRows]

omit [Fintype ι] in
/-- The left witness readback commutes with a ring homomorphism applied entrywise. -/
theorem leftMinorWitnessRead_map (φ : E →+* D) (K : Matrix r q E) :
    (leftMinorWitnessRead (m := m) (n := n) K).map φ = leftMinorWitnessRead (K.map φ) := by
  refine Matrix.ext fun i j => ?_
  rcases i with (i | i) | i <;> simp [leftMinorWitnessRead]

end Counting.FixedJoin
