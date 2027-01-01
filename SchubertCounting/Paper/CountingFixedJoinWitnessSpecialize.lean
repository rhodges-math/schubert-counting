module

public import SchubertCounting.Paper.CountingFixedJoinWitnessProduct

/-! # Specializing integral witnesses and their compositions from a split model -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E D S T ι m n t p q : Type} [Field E] [DivisionRing D] [Field S] [DivisionRing T]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t] {h d bound fixed : ℕ}

local notation "G" => MNSeries (CostGroup ι 0) E
local notation "inc" => (mapL (MNSeries.C : E →+* G))

/-- An integral split witness specializes at a fixed tuple preserving fullness
for its denominator. -/
theorem specializeIntegralWitness (ρ : D →+* Matrix (Fin h) (Fin h) S)
    (φ : E →+* D) (ψ : E →+* S) (hφ : ∀ x, ρ (φ x) = Matrix.scalar (Fin h) (ψ x))
    (Y : ι → D) (hh : 0 < h) (hFull : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) bound)
    (hm : Fintype.card m + 1 ≤ bound)
    (τ : E →+* T) (Z : Option ι → Matrix (Fin d) (Fin d) T) (hZ0 : Z none = 1)
    (hZ : ∀ l a b c, Commute (Z l a b) (τ c)) (hFixed : PreservesFullness τ Z fixed)
    (hm' : Fintype.card m ≤ fixed)
    (C : Option ι → Matrix m m (Laur E)) (U : Matrix p m (Laur E)) (V : Matrix m q (Laur E))
    (A : (Matrix m m (Laur D))ˣ)
    (hA : A.val = evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l)))
    (hInt : IsIntMat (U.map (mapL φ) * (A⁻¹).val * V.map (mapL φ))) :
    ∃ B : (Matrix (m × Fin d) (m × Fin d) (Laur T))ˣ, B.val = letterTensorLaur τ C Z ∧
      IsIntMat (rankKronR (h := d) (U.map (mapL τ)) * (B⁻¹).val *
          rankKronR (h := d) (V.map (mapL τ))) := by
  obtain ⟨J, hJ, hJInt⟩ :=
      exists_integral_freeWitness_of_split ρ φ ψ hφ Y hh hFull hm C U V A hA hInt
  obtain ⟨B, hB⟩ := isUnit_letterTensorLaur_of_fullness τ Z hZ hFixed hm' C (hJ ▸ J.isUnit)
  exact ⟨B, hB, isIntMat_fixedTuple_output τ Z hZ0 hZ hFixed hm' C U V J hJ B hB hJInt⟩

/-- A product identity in the generic split model becomes a product identity in the
free Laurent model. The larger fullness bound is used only at the split tuple. -/
theorem affineProduct_eq_of_splitEval (ρ : D →+* Matrix (Fin h) (Fin h) S)
    (φ : E →+* D) (ψ : E →+* S) (hφ : ∀ x, ρ (φ x) = Matrix.scalar (Fin h) (ψ x))
    (Y : ι → D) (hh : 0 < h) (hFull : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) bound)
    (hm : Fintype.card ((m ⊕ n) ⊕ t) + 1 ≤ bound)
    (C : Option ι → Matrix m m (Laur E)) (C' : Option ι → Matrix n n (Laur E))
    (C₀ : Option ι → Matrix t t (Laur E))
    (U : Matrix p m (Laur E)) (M : Matrix m n (Laur E)) (V : Matrix n q (Laur E))
    (U₀ : Matrix p t (Laur E)) (V₀ : Matrix t q (Laur E))
    (A : (Matrix m m (Laur D))ˣ) (B : (Matrix n n (Laur D))ˣ) (A₀ : (Matrix t t (Laur D))ˣ)
    (hA : A.val = evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l)))
    (hB : B.val = evalDivisionPencil (mapL φ) C' (fun l => MNSeries.C (Y l)))
    (hA₀ : A₀.val = evalDivisionPencil (mapL φ) C₀ (fun l => MNSeries.C (Y l)))
    (hEq : U.map (mapL φ) * (A⁻¹).val * M.map (mapL φ) * (B⁻¹).val * V.map (mapL φ) =
      U₀.map (mapL φ) * (A₀⁻¹).val * V₀.map (mapL φ))
    (J : (Matrix m m (Laur G))ˣ) (K : (Matrix n n (Laur G))ˣ) (J₀ : (Matrix t t (Laur G))ˣ)
    (hJ : J.val = letterPencilLaur C) (hK : K.val = letterPencilLaur C')
    (hJ₀ : J₀.val = letterPencilLaur C₀) :
    U.map inc * (J⁻¹).val * M.map inc * (K⁻¹).val * V.map inc =
      U₀.map inc * (J₀⁻¹).val * V₀.map inc := by
  let X := affineCascadeUnit A B (M.map (mapL φ))
  let X' := affineCascadeUnit J K (M.map inc)
  have hX : X.val = evalDivisionPencil (mapL φ) (affineCascadeCoeffs C C' M)
      (fun l => MNSeries.C (Y l)) := by
    change fromBlocks A.val (-(M.map (mapL φ))) 0 B.val = _
    rw [evalDivisionPencil_affineCascadeCoeffs, ← hA, ← hB]
  have hX' : X'.val = letterPencilLaur (affineCascadeCoeffs C C' M) := by
    change fromBlocks J.val (-(M.map inc)) 0 K.val =
      evalDivisionPencil inc (affineCascadeCoeffs C C' M) (fun l => MNSeries.C (magnusLetter l))
    rw [evalDivisionPencil_affineCascadeCoeffs]
    change _ = fromBlocks (letterPencilLaur C) (-(M.map inc)) 0 (letterPencilLaur C')
    rw [← hJ, ← hK]
  have he : (fromCols U 0).map (mapL φ) * (X⁻¹).val * (fromRows 0 V).map (mapL φ) =
      U₀.map (mapL φ) * (A₀⁻¹).val * V₀.map (mapL φ) := by
    rw [fromCols_map, fromRows_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
      affineCascade_output]
    exact hEq
  have hg := laurAffine_outputs_eq_of_splitEval ρ φ ψ hφ Y hh hFull hm
    (affineCascadeCoeffs C C' M) C₀ (fromCols U 0) (fromRows 0 V) U₀ V₀ X A₀ hX hA₀ he X' J₀ hX' hJ₀
  rw [fromCols_map, fromRows_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
    affineCascade_output] at hg
  exact hg


private theorem generic_isUnit_of_passiveSplit (ρ : D →+* Matrix (Fin h) (Fin h) S)
    (φ : E →+* D) (ψ : E →+* S) (hφ : ∀ x, ρ (φ x) = Matrix.scalar (Fin h) (ψ x))
    (Y : ι → D) (hh : 0 < h) (hFull : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) bound)
    (hm : Fintype.card m + 1 ≤ bound)
    (C : Option ι → Matrix m m (Laur E)) (A : (Matrix m m (Laur D))ˣ)
    (hA : A.val = evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l))) :
    IsUnit (letterPencilLaur C) := by
  have hint : IsIntMat ((0 : Matrix Unit m (Laur E)).map (mapL φ) * (A⁻¹).val *
      (0 : Matrix m Unit (Laur E)).map (mapL φ)) := by
    simp only [Matrix.map_zero _ (map_zero _), Matrix.zero_mul]
    exact fun _ _ => isIntL_zero
  obtain ⟨J, hJ, -⟩ := exists_integral_freeWitness_of_split ρ φ ψ hφ Y hh hFull hm C 0 0 A hA hint
  exact ⟨J, hJ⟩

/-- The product identity at the full split passive model holds after specialization
at any constant point at which the three denominators are full. -/
theorem affineProduct_eq_at_tensor_of_splitEval (ρ : D →+* Matrix (Fin h) (Fin h) S)
    (φ : E →+* D) (ψ : E →+* S) (hφ : ∀ x, ρ (φ x) = Matrix.scalar (Fin h) (ψ x))
    (Y : ι → D) (hh : 0 < h) (hFull : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) bound)
    (hm : Fintype.card ((m ⊕ n) ⊕ t) + 1 ≤ bound)
    (τ : E →+* T) (Z : Option ι → Matrix (Fin d) (Fin d) T) (hZ0 : Z none = 1)
    (hZ : ∀ l a b c, Commute (Z l a b) (τ c))
    (C : Option ι → Matrix m m (Laur E)) (C' : Option ι → Matrix n n (Laur E))
    (C₀ : Option ι → Matrix t t (Laur E))
    (U : Matrix p m (Laur E)) (M : Matrix m n (Laur E)) (V : Matrix n q (Laur E))
    (U₀ : Matrix p t (Laur E)) (V₀ : Matrix t q (Laur E))
    (A : (Matrix m m (Laur D))ˣ) (B : (Matrix n n (Laur D))ˣ) (A₀ : (Matrix t t (Laur D))ˣ)
    (hA : A.val = evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l)))
    (hB : B.val = evalDivisionPencil (mapL φ) C' (fun l => MNSeries.C (Y l)))
    (hA₀ : A₀.val = evalDivisionPencil (mapL φ) C₀ (fun l => MNSeries.C (Y l)))
    (hEq : U.map (mapL φ) * (A⁻¹).val * M.map (mapL φ) * (B⁻¹).val * V.map (mapL φ) =
      U₀.map (mapL φ) * (A₀⁻¹).val * V₀.map (mapL φ))
    (P : (Matrix (m × Fin d) (m × Fin d) (Laur T))ˣ)
    (Q : (Matrix (n × Fin d) (n × Fin d) (Laur T))ˣ)
    (P₀ : (Matrix (t × Fin d) (t × Fin d) (Laur T))ˣ)
    (hP : P.val = letterTensorLaur τ C Z) (hQ : Q.val = letterTensorLaur τ C' Z)
    (hP₀ : P₀.val = letterTensorLaur τ C₀ Z) :
    rankKronR (h := d) (U.map (mapL τ)) * (P⁻¹).val *
        rankKronR (h := d) (M.map (mapL τ)) * (Q⁻¹).val *
      rankKronR (h := d) (V.map (mapL τ)) = rankKronR (h := d) (U₀.map (mapL τ)) * (P₀⁻¹).val *
          rankKronR (h := d) (V₀.map (mapL τ)) := by
  have hSize := hm
  simp only [Fintype.card_sum] at hSize
  obtain ⟨J, hJ⟩ := generic_isUnit_of_passiveSplit ρ φ ψ hφ Y hh hFull (by omega) C A hA
  obtain ⟨K, hK⟩ := generic_isUnit_of_passiveSplit ρ φ ψ hφ Y hh hFull (by omega) C' B hB
  obtain ⟨L, hL⟩ := generic_isUnit_of_passiveSplit ρ φ ψ hφ Y hh hFull (by omega) C₀ A₀ hA₀
  exact affineProduct_eq_at_tensor τ Z hZ0 hZ C C' C₀ U M V U₀ V₀ J K L hJ hK hL
    P Q P₀ hP hQ hP₀ (affineProduct_eq_of_splitEval ρ φ ψ hφ Y hh hFull hm
      C C' C₀ U M V U₀ V₀ A B A₀ hA hB hA₀ hEq J K L hJ hK hL)


/-- The two affine output factors can be written separately. Their middle constant
maps compose in the ordinary coefficient ring before the tensor is applied. -/
theorem affineOutputs_mul_of_splitEval {w : Type} [Fintype w]
    (ρ : D →+* Matrix (Fin h) (Fin h) S)
    (φ : E →+* D) (ψ : E →+* S) (hφ : ∀ x, ρ (φ x) = Matrix.scalar (Fin h) (ψ x))
    (Y : ι → D) (hh : 0 < h) (hFull : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) bound)
    (hm : Fintype.card ((m ⊕ n) ⊕ t) + 1 ≤ bound)
    (τ : E →+* T) (Z : Option ι → Matrix (Fin d) (Fin d) T) (hZ0 : Z none = 1)
    (hZ : ∀ l a b c, Commute (Z l a b) (τ c))
    (C : Option ι → Matrix m m (Laur E)) (C' : Option ι → Matrix n n (Laur E))
    (C₀ : Option ι → Matrix t t (Laur E))
    (U : Matrix p m (Laur E)) (V : Matrix m w (Laur E))
    (U' : Matrix w n (Laur E)) (V' : Matrix n q (Laur E))
    (U₀ : Matrix p t (Laur E)) (V₀ : Matrix t q (Laur E))
    (A : (Matrix m m (Laur D))ˣ) (B : (Matrix n n (Laur D))ˣ) (A₀ : (Matrix t t (Laur D))ˣ)
    (hA : A.val = evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l)))
    (hB : B.val = evalDivisionPencil (mapL φ) C' (fun l => MNSeries.C (Y l)))
    (hA₀ : A₀.val = evalDivisionPencil (mapL φ) C₀ (fun l => MNSeries.C (Y l)))
    (hEq : (U.map (mapL φ) * (A⁻¹).val * V.map (mapL φ)) *
      (U'.map (mapL φ) * (B⁻¹).val * V'.map (mapL φ)) =
      U₀.map (mapL φ) * (A₀⁻¹).val * V₀.map (mapL φ))
    (P : (Matrix (m × Fin d) (m × Fin d) (Laur T))ˣ)
    (Q : (Matrix (n × Fin d) (n × Fin d) (Laur T))ˣ)
    (P₀ : (Matrix (t × Fin d) (t × Fin d) (Laur T))ˣ)
    (hP : P.val = letterTensorLaur τ C Z) (hQ : Q.val = letterTensorLaur τ C' Z)
    (hP₀ : P₀.val = letterTensorLaur τ C₀ Z) :
    (rankKronR (h := d) (U.map (mapL τ)) * (P⁻¹).val * rankKronR (h := d) (V.map (mapL τ))) *
      (rankKronR (h := d) (U'.map (mapL τ)) * (Q⁻¹).val * rankKronR (h := d) (V'.map (mapL τ))) =
      rankKronR (h := d) (U₀.map (mapL τ)) * (P₀⁻¹).val * rankKronR (h := d) (V₀.map (mapL τ)) := by
  have h' : U.map (mapL φ) * (A⁻¹).val * (V * U').map (mapL φ) * (B⁻¹).val * V'.map (mapL φ) =
      U₀.map (mapL φ) * (A₀⁻¹).val * V₀.map (mapL φ) := by
    simpa only [Matrix.map_mul, Matrix.mul_assoc] using hEq
  have h := affineProduct_eq_at_tensor_of_splitEval ρ φ ψ hφ Y hh hFull hm τ Z hZ0 hZ
    C C' C₀ U (V * U') V' U₀ V₀ A B A₀ hA hB hA₀ h' P Q P₀ hP hQ hP₀
  rw [Matrix.map_mul, ← kronR_mul_kronR] at h
  simpa only [Matrix.mul_assoc] using h

end Counting.FixedJoin
