module

public import SchubertCounting.Paper.CountingFixedJoinScalarTensorTransfer
public import SchubertCounting.Paper.CountingFixedJoinScalarExactProfile
public import SchubertCounting.Paper.CountingFixedJoinScalarComputed

/-! # Matching the scalar initial block to the ordinary tensor inverse -/

@[expose] public section

namespace Counting.FixedJoin

open CentralMultivar GaussSeries Matrix SkewFields

noncomputable section

attribute [local instance] scalarCoordinateOrder scalarCoordinateWF

variable {k D F : Type} [Field k] [DivisionRing D] [Field F] [Algebra k D]
  {g r s a b bound : ℕ}

local notation "V" => FoldedPassiveVar g a
local notation "R" => RationalVarField F V
local notation "ActLaur" => Laur (MNSeries (CostGroup (Fin g) 0) D)

/-- Repeat the given row and column in the two tensor factors of an ordinary inverse. -/
def scalarTensorOutput {K : Type*} [Field K] (u v : Fin s → K)
    (A : Matrix ((Fin s × Fin b) × Fin a) ((Fin s × Fin b) × Fin a) (Laur K)) :
    Matrix ((Unit × Fin b) × Fin a) ((Unit × Fin b) × Fin a) (Laur K) :=
  rankKronR (rankKronR (replicateRow Unit (MNSeries.C ∘ u))) * A *
    rankKronR (rankKronR (replicateCol Unit (MNSeries.C ∘ v)))

/-- The ordinary output commutes with a scalar coefficient map. -/
theorem scalarTensorOutput_map {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (u v : Fin s → K) (A : Matrix ((Fin s × Fin b) × Fin a) ((Fin s × Fin b) × Fin a) (Laur K)) :
    (scalarTensorOutput u v A).map (mapL φ) =
      scalarTensorOutput (φ ∘ u) (φ ∘ v) (A.map (mapL φ)) := by
  have hu : (replicateRow Unit (MNSeries.C ∘ u)).map (mapL φ) =
      replicateRow Unit (MNSeries.C ∘ (φ ∘ u)) :=
    Matrix.ext fun i j => by simp [replicateRow, mapL_C]
  have hv : (replicateCol Unit (MNSeries.C ∘ v)).map (mapL φ) =
      replicateCol Unit (MNSeries.C ∘ (φ ∘ v)) :=
    Matrix.ext fun i j => by simp [replicateCol, mapL_C]
  simp only [scalarTensorOutput, Matrix.map_mul, scalarKron_map, hu, hv]

/-- The leading block over the central active field remains invertible after splitting. -/
theorem scalarCentralOutput_profile
    (ρ : D →+* Matrix (Fin b) (Fin b) F) (ψ : k →+* F)
    (hφ : ∀ x, ρ (algebraMap k D x) = Matrix.scalar (Fin b) (ψ x))
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) (Laur k)) (Y : Fin r → D)
    (hFull : PreservesFullness (foldedFractionConst (ι := V)) (scalarCentralTuple D g a) bound)
    (hSize : s + 1 ≤ bound)
    (J : (Matrix (Fin s) (Fin s) ActLaur)ˣ)
    (hJ : J.val = letterPencilLaur (activeXCoeffs C Y))
    (A : (Matrix (Fin s × Fin a) (Fin s × Fin a) (Laur (Frac D V)))ˣ)
    (hA : A.val = letterTensorLaur foldedFractionConst (activeXCoeffs C Y)
        (scalarCentralTuple D g a))
    (u v : Fin s → k) :
    let e := scalarSplitIndex (Fin s) (Fin b) a
    let ψ' := (algebraMap F R).comp ψ
    let I := (laurRegularFlat (splitCentralFraction (ι := V) ρ) (A⁻¹).val).submatrix e e
    ExactScalarProfile (scalarTensorOutput (ψ' ∘ u) (ψ' ∘ v) I)
      (ordL (genericScalarOutput J (mapL (algebraMap k D) ∘ MNSeries.C ∘ u)
        (mapL (algebraMap k D) ∘ MNSeries.C ∘ v))) := by
  dsimp only
  let U₀ : Matrix Unit (Fin s) (Laur k) := replicateRow Unit (MNSeries.C ∘ u)
  let V₀ : Matrix (Fin s) Unit (Laur k) := replicateCol Unit (MNSeries.C ∘ v)
  let U := U₀.map (mapL (algebraMap k D))
  let V' := V₀.map (mapL (algebraMap k D))
  let η : D →+* Frac D V := foldedFractionConst
  let ρ' := splitCentralFraction (ι := V) ρ
  let φ := η.comp (algebraMap k D)
  let ψ' := (algebraMap F R).comp ψ
  have hφ' (x : k) : ρ' (φ x) = Matrix.scalar (Fin b) (ψ' x) := by
    change splitCentralFraction (ι := V) ρ (foldedFractionConst (algebraMap k D x)) =
      Matrix.scalar (Fin b) (ψ' x)
    rw [foldedFraction_split_const, hφ]
    refine Matrix.ext fun p q => ?_
    by_cases h : p = q <;> simp [Matrix.scalar_apply, h, ψ']
  let P := rankKronR (h := a) (U.map (mapL η)) * (A⁻¹).val *
    rankKronR (h := a) (V'.map (mapL η))
  let f := genericScalarOutput J (mapL (algebraMap k D) ∘ MNSeries.C ∘ u)
    (mapL (algebraMap k D) ∘ MNSeries.C ∘ v)
  have hp : ScalarOutputProfile f P := by
    have H := fixedTuple_output_profile η (scalarCentralTuple D g a) scalarCentralTuple_none
      scalarCentralTuple_comm hFull hSize (activeXCoeffs C Y) U V' J hJ A hA
    dsimp only at H
    let inc : Laur D →+* ActLaur := mapL (MNSeries.C : D →+* MNSeries (CostGroup (Fin g) 0) D)
    have hf : genericScalarOutput J (mapL (algebraMap k D) ∘ MNSeries.C ∘ u)
        (mapL (algebraMap k D) ∘ MNSeries.C ∘ v) =
      (U.map inc * (J⁻¹).val * V'.map inc) () () := rfl
    dsimp only [f]
    rw [hf]
    rcases H with ⟨hz, hP⟩ | ⟨hn, hLead, hLo⟩
    · exact Or.inl ⟨by rw [hz, Matrix.zero_apply], hP⟩
    · exact Or.inr ⟨fun h => hn (Matrix.ext fun ⟨⟩ ⟨⟩ => h), hLead, hLo⟩
  let eS := scalarSplitIndex (Fin s) (Fin b) a
  let eO := scalarSplitIndex Unit (Fin b) a
  have hρU : laurRegularFlat ρ' (U.map (mapL η)) =
      rankKronR (replicateRow Unit (MNSeries.C ∘ (ψ' ∘ u))) := by
    have hU : U.map (mapL η) = U₀.map (mapL φ) := by
      rw [show U = U₀.map (mapL (algebraMap k D)) from rfl, Matrix.map_map,
        ← RingHom.coe_comp, scalarMapL_comp]
    rw [hU, laurRegularFlat_mapL_scalar ρ' φ ψ' hφ']
    congr 1
    refine Matrix.ext fun i j => ?_
    simp [U₀, replicateRow, mapL_C]
  have hρV : laurRegularFlat ρ' (V'.map (mapL η)) =
      rankKronR (replicateCol Unit (MNSeries.C ∘ (ψ' ∘ v))) := by
    have hV : V'.map (mapL η) = V₀.map (mapL φ) := by
      rw [show V' = V₀.map (mapL (algebraMap k D)) from rfl, Matrix.map_map,
        ← RingHom.coe_comp, scalarMapL_comp]
    rw [hV, laurRegularFlat_mapL_scalar ρ' φ ψ' hφ']
    congr 1
    refine Matrix.ext fun i j => ?_
    simp [V₀, replicateCol, mapL_C]
  have hP : (laurRegularFlat ρ' P).submatrix eO eO =
      scalarTensorOutput (ψ' ∘ u) (ψ' ∘ v) ((laurRegularFlat ρ' (A⁻¹).val).submatrix eS eS) := by
    dsimp only [P]
    rw [laurRegularFlat_mul, laurRegularFlat_mul, ← Matrix.submatrix_mul_equiv _ _ eO eS eO,
      ← Matrix.submatrix_mul_equiv _ _ eO eS eS]
    simp only [eO, eS, scalarRegularFlat_kron, hρU, hρV, scalarTensorOutput]
  exact hP ▸ (ExactScalarProfile.submatrix_iff eO _ _).mpr (hp.toExact.regularFlat ρ')

/-- The intrinsic order of the active scalar is the difference of the two
unscaled determinant orders, provided the defining square and its border have
the orders of the corresponding two-group pencils. -/
theorem scalarActiveOrder_eq_deltas
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k)
    (cost : Fin g ⊕ Fin r → ℤ) (Y : Fin r → D) (u v : Fin s → k)
    (J : (Matrix (Fin s) (Fin s) ActLaur)ˣ)
    (hJ : J.val = letterPencilLaur (activeXCoeffs (OrderPrice.valuedCoefficients C cost) Y))
    (hBase : detOrder J.val = detOrder (twoGroupCostedPencil C cost))
    (hBorder : detOrder (letterPencilLaur (activeXCoeffs
      (OrderPrice.valuedCoefficients (productOrderBorder C u v) cost) Y)) =
      detOrder (twoGroupCostedPencil (productOrderBorder C u v) cost)) :
    ordL (genericScalarOutput J (mapL (algebraMap k D) ∘ MNSeries.C ∘ u)
      (mapL (algebraMap k D) ∘ MNSeries.C ∘ v)) = productScalarIntrinsicOrder C cost u v := by
  let B := letterPencilLaur (activeXCoeffs (OrderPrice.valuedCoefficients
    (productOrderBorder C u v) cost) Y)
  let f := Equiv.sumCongr (Equiv.refl (Fin s)) (Equiv.ofUnique Unit (Fin 1))
  let e : Fin s ⊕ Unit ≃ Fin (s + 1) := f.trans finSumFinEquiv
  let φ : k →+* ActLaur := (mapL (MNSeries.C : D →+* MNSeries (CostGroup (Fin g) 0) D)).comp
    ((mapL (algebraMap k D)).comp MNSeries.C)
  have he (i : Fin s ⊕ Unit) : finSumFinEquiv.symm (e i) = f i :=
    Equiv.symm_apply_apply _ _
  have hB : B.submatrix e e =
      fromBlocks J.val ((replicateCol Unit v).map φ) ((replicateRow Unit u).map φ) 0 := by
    rw [hJ]
    refine Matrix.ext fun i j => ?_
    cases i <;> cases j <;>
      simp [B, letterPencilLaur, activeXCoeffs, evalDivisionPencil, OrderPrice.valuedCoefficients,
        productOrderBorder, he, f, piPow_zero, φ]
  obtain ⟨d, hd⟩ := exists_isOrdDet J.isUnit
  have hD := detOrder_submatrix_equiv B e
  rw [hB, detOrder_inverse_border J hd, detOrder_unitIndex] at hD
  change (d : WithTop ℤ) + ordL (genericScalarOutput J (mapL (algebraMap k D) ∘ MNSeries.C ∘ u)
    (mapL (algebraMap k D) ∘ MNSeries.C ∘ v)) = detOrder B at hD
  change detOrder B = _ at hBorder
  unfold productScalarIntrinsicOrder
  rw [← hBorder, ← hBase, ← hD, detOrder_eq_finite hd, add_comm (d : WithTop ℤ),
      sub_eq_add_neg, add_assoc]
  have hdCancel : (d : WithTop ℤ) + -(d : WithTop ℤ) = 0 := by
    rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
    simp
  rw [hdCancel, add_zero]

end

end Counting.FixedJoin
