module

public import SchubertCounting.Paper.CountingFixedJoinWitnessSelectedTensor

/-! # Exact identities of the specialized selected-minor blocks -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E D S T ι m n r p q w : Type} [Field E] [DivisionRing D] [Field S] [DivisionRing T]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] {h d bound fixed : ℕ}

/-- The selected right minor gives an integral block satisfying the corresponding
identity at the fixed passive tuple. -/
theorem specializeRightMinorFactor [Fintype p]
    (ρ : D →+* Matrix (Fin h) (Fin h) S)
    (φ : E →+* D) (ψ : E →+* S) (hφ : ∀ x, ρ (φ x) = Matrix.scalar (Fin h) (ψ x))
    (Y : ι → D) (hh : 0 < h) (hFull : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) bound)
    (hm : Fintype.card ((m ⊕ ((m ⊕ n) ⊕ r)) ⊕ n) + 1 ≤ bound)
    (τ : E →+* T) (Z : Option ι → Matrix (Fin d) (Fin d) T) (hZ0 : Z none = 1)
    (hZ : ∀ l a b c, Commute (Z l a b) (τ c)) (hFixed : PreservesFullness τ Z fixed)
    (hm' : Fintype.card ((m ⊕ n) ⊕ r) ≤ fixed)
    (C : Option ι → Matrix m m (Laur E)) (C' : Option ι → Matrix n n (Laur E))
    (V : Matrix m r (Laur E)) (R : Matrix r m (Laur E)) (S₀ : Matrix r n (Laur E))
    (K : Matrix p r (Laur E)) (W : Matrix n q (Laur E))
    (U₀ : Matrix w m (Laur E)) (V₀ : Matrix m p (Laur E))
    (U₁ : Matrix w n (Laur E)) (V₁ : Matrix n q (Laur E))
    (A : (Matrix m m (Laur D))ˣ) (A' : (Matrix n n (Laur D))ˣ)
    (hA : A.val = evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l)))
    (hA' : A'.val = evalDivisionPencil (mapL φ) C' (fun l => MNSeries.C (Y l)))
    (B : (Matrix ((m ⊕ n) ⊕ r) ((m ⊕ n) ⊕ r) (Laur D))ˣ)
    (hB : B.val = minorWitnessSquare A.val A'.val (V.map (mapL φ)) (R.map (mapL φ))
        (S₀.map (mapL φ)))
    (hInt : IsIntMat
        (minorWitnessRead (K.map (mapL φ)) * (B⁻¹).val * minorWitnessCols (W.map (mapL φ))))
    (hEq : (U₀.map (mapL φ) * (A⁻¹).val * V₀.map (mapL φ)) *
      (minorWitnessRead (K.map (mapL φ)) * (B⁻¹).val * minorWitnessCols (W.map (mapL φ))) =
        U₁.map (mapL φ) * (A'⁻¹).val * V₁.map (mapL φ))
    (A₀ : (Matrix (m × Fin d) (m × Fin d) (Laur T))ˣ)
    (A₁ : (Matrix (n × Fin d) (n × Fin d) (Laur T))ˣ)
    (hA₀ : A₀.val = letterTensorLaur τ C Z) (hA₁ : A₁.val = letterTensorLaur τ C' Z) :
    ∃ X : Matrix (p × Fin d) (q × Fin d) (Laur T), IsIntMat X ∧
      (rankKronR (h := d) (U₀.map (mapL τ)) * (A₀⁻¹).val *
          rankKronR (h := d) (V₀.map (mapL τ))) * X =
        rankKronR (h := d) (U₁.map (mapL τ)) * (A₁⁻¹).val *
            rankKronR (h := d) (V₁.map (mapL τ)) := by
  let Cw := minorWitnessCoeffs C C' V R S₀
  let Uw := minorWitnessRead (m := m) (n := n) K
  let Vw := minorWitnessCols (m := m) (r := r) W
  have hb : B.val = evalDivisionPencil (mapL φ) Cw (fun l => MNSeries.C (Y l)) := by
    change _ = evalDivisionPencil (mapL φ) (minorWitnessCoeffs C C' V R S₀)
        (fun l => MNSeries.C (Y l))
    rw [evalDivisionPencil_minorWitnessCoeffs, ← hA, ← hA', hB]
  have hm₀ : Fintype.card ((m ⊕ n) ⊕ r) + 1 ≤ bound := by
    simp only [Fintype.card_sum] at hm ⊢
    omega
  obtain ⟨P, hP, hp⟩ := specializeIntegralRightMinor ρ φ ψ hφ Y hh hFull hm₀ τ Z hZ0 hZ hFixed hm'
    C C' V R S₀ K W A A' hA hA' B hB hInt
  let X : Matrix (p × Fin d) (q × Fin d) (Laur T) :=
    rankKronR (h := d) (Uw.map (mapL τ)) * (P⁻¹).val * rankKronR (h := d) (Vw.map (mapL τ))
  have hEq' : (U₀.map (mapL φ) * (A⁻¹).val * V₀.map (mapL φ)) *
      (Uw.map (mapL φ) * (B⁻¹).val * Vw.map (mapL φ)) =
        U₁.map (mapL φ) * (A'⁻¹).val * V₁.map (mapL φ) := by
    dsimp only [Uw, Vw]
    rwa [minorWitnessRead_map, minorWitnessInput_map]
  exact ⟨X, hp, affineOutputs_mul_of_splitEval ρ φ ψ hφ Y hh hFull hm τ Z hZ0 hZ
    C Cw C' U₀ V₀ Uw Vw U₁ V₁ A B A' hA hb hA' hEq' A₀ P A₁ hA₀ hP hA₁⟩

/-- The selected left minor gives an integral block satisfying the corresponding
identity at the fixed passive tuple. -/
theorem specializeLeftMinorFactor [Fintype q]
    (ρ : D →+* Matrix (Fin h) (Fin h) S)
    (φ : E →+* D) (ψ : E →+* S) (hφ : ∀ x, ρ (φ x) = Matrix.scalar (Fin h) (ψ x))
    (Y : ι → D) (hh : 0 < h) (hFull : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) bound)
    (hm : Fintype.card ((((m ⊕ n) ⊕ r) ⊕ m) ⊕ n) + 1 ≤ bound)
    (τ : E →+* T) (Z : Option ι → Matrix (Fin d) (Fin d) T) (hZ0 : Z none = 1)
    (hZ : ∀ l a b c, Commute (Z l a b) (τ c)) (hFixed : PreservesFullness τ Z fixed)
    (hm' : Fintype.card ((m ⊕ n) ⊕ r) ≤ fixed)
    (C : Option ι → Matrix m m (Laur E)) (C' : Option ι → Matrix n n (Laur E))
    (V : Matrix r m (Laur E)) (R : Matrix m r (Laur E)) (S₀ : Matrix n r (Laur E))
    (K : Matrix r q (Laur E)) (W : Matrix p n (Laur E))
    (U₀ : Matrix q m (Laur E)) (V₀ : Matrix m w (Laur E))
    (U₁ : Matrix p n (Laur E)) (V₁ : Matrix n w (Laur E))
    (A : (Matrix m m (Laur D))ˣ) (A' : (Matrix n n (Laur D))ˣ)
    (hA : A.val = evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l)))
    (hA' : A'.val = evalDivisionPencil (mapL φ) C' (fun l => MNSeries.C (Y l)))
    (B : (Matrix ((m ⊕ n) ⊕ r) ((m ⊕ n) ⊕ r) (Laur D))ˣ)
    (hB : B.val = leftMinorWitnessSquare A.val A'.val (V.map (mapL φ)) (R.map (mapL φ))
        (S₀.map (mapL φ)))
    (hInt : IsIntMat (leftMinorWitnessRows (W.map (mapL φ)) * (B⁻¹).val *
        leftMinorWitnessRead (K.map (mapL φ))))
    (hEq : (leftMinorWitnessRows (W.map (mapL φ)) * (B⁻¹).val *
        leftMinorWitnessRead (K.map (mapL φ))) *
      (U₀.map (mapL φ) * (A⁻¹).val * V₀.map (mapL φ)) =
        U₁.map (mapL φ) * (A'⁻¹).val * V₁.map (mapL φ))
    (A₀ : (Matrix (m × Fin d) (m × Fin d) (Laur T))ˣ)
    (A₁ : (Matrix (n × Fin d) (n × Fin d) (Laur T))ˣ)
    (hA₀ : A₀.val = letterTensorLaur τ C Z) (hA₁ : A₁.val = letterTensorLaur τ C' Z) :
    ∃ X : Matrix (p × Fin d) (q × Fin d) (Laur T), IsIntMat X ∧
      X * (rankKronR (h := d) (U₀.map (mapL τ)) * (A₀⁻¹).val *
          rankKronR (h := d) (V₀.map (mapL τ))) =
        rankKronR (h := d) (U₁.map (mapL τ)) * (A₁⁻¹).val *
            rankKronR (h := d) (V₁.map (mapL τ)) := by
  let Cw := leftMinorWitnessCoeffs C C' V R S₀
  let Uw := leftMinorWitnessRows (m := m) (r := r) W
  let Vw := leftMinorWitnessRead (m := m) (n := n) K
  have hb : B.val = evalDivisionPencil (mapL φ) Cw (fun l => MNSeries.C (Y l)) := by
    change _ = evalDivisionPencil (mapL φ) (leftMinorWitnessCoeffs C C' V R S₀)
        (fun l => MNSeries.C (Y l))
    rw [evalDivisionPencil_leftWitnessCoeffs, ← hA, ← hA', hB]
  have hm₀ : Fintype.card ((m ⊕ n) ⊕ r) + 1 ≤ bound := by
    simp only [Fintype.card_sum] at hm ⊢
    omega
  obtain ⟨P, hP, hp⟩ := specializeIntegralLeftMinor ρ φ ψ hφ Y hh hFull hm₀ τ Z hZ0 hZ hFixed hm'
    C C' V R S₀ K W A A' hA hA' B hB hInt
  let X : Matrix (p × Fin d) (q × Fin d) (Laur T) :=
    rankKronR (h := d) (Uw.map (mapL τ)) * (P⁻¹).val * rankKronR (h := d) (Vw.map (mapL τ))
  have hEq' : (Uw.map (mapL φ) * (B⁻¹).val * Vw.map (mapL φ)) *
      (U₀.map (mapL φ) * (A⁻¹).val * V₀.map (mapL φ)) =
        U₁.map (mapL φ) * (A'⁻¹).val * V₁.map (mapL φ) := by
    dsimp only [Uw, Vw]
    rwa [leftMinorWitnessInput_map, leftMinorWitnessRead_map]
  exact ⟨X, hp, affineOutputs_mul_of_splitEval ρ φ ψ hφ Y hh hFull hm τ Z hZ0 hZ
    Cw C C' Uw Vw U₀ V₀ U₁ V₁ B A A' hb hA hA' hEq' P A₀ A₁ hP hA₀ hA₁⟩

end Counting.FixedJoin
