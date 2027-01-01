module

public import SchubertCounting.Paper.CountingFixedJoinWitnessSpecialize
public import SchubertCounting.Paper.CountingFixedJoinWitnessEvaluation

/-! # Integral selected-minor outputs at the final passive tuple -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E D S T ι m n r p q : Type} [Field E] [DivisionRing D] [Field S] [DivisionRing T]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] {h d bound fixed : ℕ}

/-- The right selected-minor witness remains integral after specializing the passive
letters. Its denominator has just the two pencils and the minor coordinates as states. -/
theorem specializeIntegralRightMinor
    (ρ : D →+* Matrix (Fin h) (Fin h) S)
    (φ : E →+* D) (ψ : E →+* S) (hφ : ∀ x, ρ (φ x) = Matrix.scalar (Fin h) (ψ x))
    (Y : ι → D) (hh : 0 < h) (hFull : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) bound)
    (hm : Fintype.card ((m ⊕ n) ⊕ r) + 1 ≤ bound)
    (τ : E →+* T) (Z : Option ι → Matrix (Fin d) (Fin d) T) (hZ0 : Z none = 1)
    (hZ : ∀ l a b c, Commute (Z l a b) (τ c)) (hFixed : PreservesFullness τ Z fixed)
    (hm' : Fintype.card ((m ⊕ n) ⊕ r) ≤ fixed)
    (C : Option ι → Matrix m m (Laur E)) (C' : Option ι → Matrix n n (Laur E))
    (V : Matrix m r (Laur E)) (R : Matrix r m (Laur E)) (S₀ : Matrix r n (Laur E))
    (K : Matrix p r (Laur E)) (W : Matrix n q (Laur E))
    (A : (Matrix m m (Laur D))ˣ) (A' : (Matrix n n (Laur D))ˣ)
    (hA : A.val = evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l)))
    (hA' : A'.val = evalDivisionPencil (mapL φ) C' (fun l => MNSeries.C (Y l)))
    (B : (Matrix ((m ⊕ n) ⊕ r) ((m ⊕ n) ⊕ r) (Laur D))ˣ)
    (hB : B.val = minorWitnessSquare A.val A'.val (V.map (mapL φ)) (R.map (mapL φ))
        (S₀.map (mapL φ)))
    (hInt : IsIntMat
        (minorWitnessRead (K.map (mapL φ)) * (B⁻¹).val * minorWitnessCols (W.map (mapL φ)))) :
    ∃ P : (Matrix (((m ⊕ n) ⊕ r) × Fin d) (((m ⊕ n) ⊕ r) × Fin d) (Laur T))ˣ,
      P.val = letterTensorLaur τ (minorWitnessCoeffs C C' V R S₀) Z ∧
      IsIntMat (rankKronR ((minorWitnessRead K).map (mapL τ)) * (P⁻¹).val *
        rankKronR ((minorWitnessCols W).map (mapL τ))) := by
  have hb : B.val = evalDivisionPencil (mapL φ) (minorWitnessCoeffs C C' V R S₀)
      (fun l => MNSeries.C (Y l)) := by
    rw [evalDivisionPencil_minorWitnessCoeffs, ← hA, ← hA', hB]
  apply specializeIntegralWitness ρ φ ψ hφ Y hh hFull hm τ Z hZ0 hZ hFixed hm'
    (minorWitnessCoeffs C C' V R S₀) (minorWitnessRead K) (minorWitnessCols W) B hb
  rwa [minorWitnessRead_map, minorWitnessInput_map]

/-- The left selected-minor witness has the same passive specialization and state bound. -/
theorem specializeIntegralLeftMinor
    (ρ : D →+* Matrix (Fin h) (Fin h) S)
    (φ : E →+* D) (ψ : E →+* S) (hφ : ∀ x, ρ (φ x) = Matrix.scalar (Fin h) (ψ x))
    (Y : ι → D) (hh : 0 < h) (hFull : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) bound)
    (hm : Fintype.card ((m ⊕ n) ⊕ r) + 1 ≤ bound)
    (τ : E →+* T) (Z : Option ι → Matrix (Fin d) (Fin d) T) (hZ0 : Z none = 1)
    (hZ : ∀ l a b c, Commute (Z l a b) (τ c)) (hFixed : PreservesFullness τ Z fixed)
    (hm' : Fintype.card ((m ⊕ n) ⊕ r) ≤ fixed)
    (C : Option ι → Matrix m m (Laur E)) (C' : Option ι → Matrix n n (Laur E))
    (V : Matrix r m (Laur E)) (R : Matrix m r (Laur E)) (S₀ : Matrix n r (Laur E))
    (K : Matrix r q (Laur E)) (W : Matrix p n (Laur E))
    (A : (Matrix m m (Laur D))ˣ) (A' : (Matrix n n (Laur D))ˣ)
    (hA : A.val = evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l)))
    (hA' : A'.val = evalDivisionPencil (mapL φ) C' (fun l => MNSeries.C (Y l)))
    (B : (Matrix ((m ⊕ n) ⊕ r) ((m ⊕ n) ⊕ r) (Laur D))ˣ)
    (hB : B.val = leftMinorWitnessSquare A.val A'.val (V.map (mapL φ)) (R.map (mapL φ))
        (S₀.map (mapL φ)))
    (hInt : IsIntMat (leftMinorWitnessRows (W.map (mapL φ)) * (B⁻¹).val *
      leftMinorWitnessRead (K.map (mapL φ)))) :
    ∃ P : (Matrix (((m ⊕ n) ⊕ r) × Fin d) (((m ⊕ n) ⊕ r) × Fin d) (Laur T))ˣ,
      P.val = letterTensorLaur τ (leftMinorWitnessCoeffs C C' V R S₀) Z ∧
      IsIntMat (rankKronR ((leftMinorWitnessRows W).map (mapL τ)) * (P⁻¹).val *
        rankKronR ((leftMinorWitnessRead K).map (mapL τ))) := by
  have hb : B.val = evalDivisionPencil (mapL φ) (leftMinorWitnessCoeffs C C' V R S₀)
      (fun l => MNSeries.C (Y l)) := by
    rw [evalDivisionPencil_leftWitnessCoeffs, ← hA, ← hA', hB]
  apply specializeIntegralWitness ρ φ ψ hφ Y hh hFull hm τ Z hZ0 hZ hFixed hm'
    (leftMinorWitnessCoeffs C C' V R S₀) (leftMinorWitnessRows W) (leftMinorWitnessRead K) B hb
  rwa [leftMinorWitnessInput_map, leftMinorWitnessRead_map]

end Counting.FixedJoin
