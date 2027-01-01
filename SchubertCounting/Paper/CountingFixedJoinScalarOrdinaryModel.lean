module

public import SchubertCounting.Paper.CountingFixedJoinScalarTensorOutput
public import SchubertCounting.Paper.CountingTensorPolynomialDomain

/-! # Ordinary scalar profile from an active central coefficient model -/

@[expose] public section

namespace Counting.FixedJoin

open CentralMultivar GaussSeries Matrix SkewFields

noncomputable section

attribute [local instance] scalarCoordinateOrder scalarCoordinateWF

/-- The signed pencil at the ordinary independent tensor coordinates. -/
def scalarOrdinarySquare {k : Type} [Field k] {g r s : ℕ}
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k)
    (cost : Fin g ⊕ Fin r → ℤ) (a b : ℕ) :
    Matrix ((Fin s × Fin b) × Fin a) ((Fin s × Fin b) × Fin a)
      (Laur (TensorGenField k (Fin g) (Fin r) a b)) :=
  twoGroupTensorLaur (fun l => (OrderPrice.valuedCoefficients C cost l).map
    (mapL (algebraMap k (TensorGenField k (Fin g) (Fin r) a b))))
    (tensorGenericFirst k g r a b) (tensorGenericSecond k g r a b)

/-- Determinant stabilization and the exact initial blocks at ordinary tensor sizes. -/
def ScalarOrdinaryAgreement {k : Type} [Field k] {g r s : ℕ}
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k)
    (cost : Fin g ⊕ Fin r → ℤ) (a b : ℕ) : Prop :=
  detOrder (scalarOrdinarySquare C cost a b) =
    scaleDetOrder (a * b) (detOrder (twoGroupCostedPencil C cost)) ∧
  ∀ (u v : Fin s → k)
    (A : (Matrix ((Fin s × Fin b) × Fin a) ((Fin s × Fin b) × Fin a)
      (Laur (TensorGenField k (Fin g) (Fin r) a b)))ˣ),
    A.val = scalarOrdinarySquare C cost a b →
    ExactScalarProfile (scalarTensorOutput (algebraMap k _ ∘ u)
      (algebraMap k _ ∘ v) (A⁻¹).val) (productScalarIntrinsicOrder C cost u v)

section Split

variable {k D F : Type} [Field k] [DivisionRing D] [Field F] {g r s a b : ℕ}

local notation "T" => TensorGenField k (Fin g) (Fin r) a b

private theorem scalarOrdinary_splitDet (hb : 0 < b) (ρ : D →+* Matrix (Fin b) (Fin b) F)
    (χ : T →+* F) (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k)
    (cost : Fin g ⊕ Fin r → ℤ) (P : Matrix (Fin s × Fin a) (Fin s × Fin a) (Laur D))
    (hSquare : (scalarOrdinarySquare C cost a b).map (mapL χ) =
      (laurRegularFlat ρ P).submatrix (scalarSplitIndex (Fin s) (Fin b) a)
        (scalarSplitIndex (Fin s) (Fin b) a))
    (d : WithTop ℤ) (hP : detOrder P = scaleDetOrder a d) :
    detOrder (scalarOrdinarySquare C cost a b) = scaleDetOrder (a * b) d := by
  let _ : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  rw [← detOrder_mapL χ (scalarOrdinarySquare C cost a b), hSquare, detOrder_submatrix_equiv,
    detOrder_laurRegularFlat, Fintype.card_fin, hP, scaleDetOrder_comp, Nat.mul_comm b a]

private theorem scalarOrdinary_splitProfile (ρ : D →+* Matrix (Fin b) (Fin b) F)
    (χ : T →+* F) (u v : Fin s → T) {d : WithTop ℤ}
    (A : (Matrix ((Fin s × Fin b) × Fin a) ((Fin s × Fin b) × Fin a) (Laur T))ˣ)
    (Q : (Matrix (Fin s × Fin a) (Fin s × Fin a) (Laur D))ˣ)
    (hSquare : A.val.map (mapL χ) =
      (laurRegularFlat ρ Q.val).submatrix (scalarSplitIndex (Fin s) (Fin b) a)
        (scalarSplitIndex (Fin s) (Fin b) a))
    (hOut : ExactScalarProfile (scalarTensorOutput (χ ∘ u) (χ ∘ v)
      ((laurRegularFlat ρ (Q⁻¹).val).submatrix (scalarSplitIndex (Fin s) (Fin b) a)
        (scalarSplitIndex (Fin s) (Fin b) a))) d) :
    ExactScalarProfile (scalarTensorOutput u v (A⁻¹).val) d := by
  let e := scalarSplitIndex (Fin s) (Fin b) a
  let Q' := (laurRegularFlatUnit ρ Q).map (Matrix.reindexRingEquiv (Laur F) e.symm).toMonoidHom
  have hUnit : A.map (mapL χ).mapMatrix.toMonoidHom = Q' :=
    Units.ext hSquare
  have hInv : (A⁻¹).val.map (mapL χ) = (laurRegularFlat ρ (Q⁻¹).val).submatrix e e :=
    congrArg (fun X : (Matrix ((Fin s × Fin b) × Fin a) _ (Laur F))ˣ => (X⁻¹).val) hUnit
  apply (ExactScalarProfile.map_iff χ _ _).mp
  rw [scalarTensorOutput_map, hInv]
  exact hOut

end Split

section Active

variable {k D F : Type} [Field k] [DivisionRing D] [Field F] [Algebra k D]
  {g r s a b bound : ℕ}

local notation "ξ" => FoldedPassiveVar g a
local notation "K" => RationalVarField F ξ
local notation "T" => TensorGenField k (Fin g) (Fin r) a b

private theorem scalarOrdinary_profile_of_activeData
    (ρ : D →+* Matrix (Fin b) (Fin b) F) (ψ : k →+* F)
    (hφ : ∀ x, ρ (algebraMap k D x) = Matrix.scalar (Fin b) (ψ x))
    (χ : T →+* K) (hχ : ∀ x, χ (algebraMap k T x) = algebraMap F K (ψ x))
    (Y : Fin r → D) (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k)
    (cost : Fin g ⊕ Fin r → ℤ)
    (hCompare : ∀ {t : ℕ}, t ≤ s + 1 →
      ∀ B : Option (Fin g ⊕ Fin r) → Matrix (Fin t) (Fin t) (Laur k),
        detOrder (letterPencilLaur (activeXCoeffs B Y)) = detOrder (twoGroupPencilLaur B))
    (hFull : PreservesFullness (foldedFractionConst (ι := ξ)) (scalarCentralTuple D g a) bound)
    (hs : s + 1 ≤ bound) (u v : Fin s → k)
    (J : (Matrix (Fin s) (Fin s) (Laur (MNSeries (CostGroup (Fin g) 0) D)))ˣ)
    (hJ : J.val = letterPencilLaur (activeXCoeffs (OrderPrice.valuedCoefficients C cost) Y))
    (Q : (Matrix (Fin s × Fin a) (Fin s × Fin a) (Laur (Frac D ξ)))ˣ)
    (hQ : Q.val = letterTensorLaur foldedFractionConst
      (activeXCoeffs (OrderPrice.valuedCoefficients C cost) Y) (scalarCentralTuple D g a))
    (A : (Matrix ((Fin s × Fin b) × Fin a) ((Fin s × Fin b) × Fin a) (Laur T))ˣ)
    (hSquare : A.val.map (mapL χ) =
      (laurRegularFlat (splitCentralFraction (ι := ξ) ρ) Q.val).submatrix
        (scalarSplitIndex (Fin s) (Fin b) a) (scalarSplitIndex (Fin s) (Fin b) a)) :
    ExactScalarProfile (scalarTensorOutput (algebraMap k T ∘ u)
      (algebraMap k T ∘ v) (A⁻¹).val) (productScalarIntrinsicOrder C cost u v) := by
  have hZ : detOrder J.val = detOrder (twoGroupCostedPencil C cost) :=
    (congrArg detOrder hJ).trans ((hCompare (Nat.le_succ s) _).trans
      (congrArg detOrder (OrderPrice.twoGroupPencilLaur_valued C cost)))
  have hBorder := (hCompare (t := s + 1) le_rfl
    (OrderPrice.valuedCoefficients (productOrderBorder C u v) cost)).trans
      (congrArg detOrder (OrderPrice.twoGroupPencilLaur_valued (productOrderBorder C u v) cost))
  have hDelta := scalarActiveOrder_eq_deltas C cost Y u v J hJ hZ hBorder
  have hOut := scalarCentralOutput_profile ρ ψ hφ (OrderPrice.valuedCoefficients C cost) Y
    hFull hs J hJ Q hQ u v
  have hConst (u : Fin s → k) :
      χ ∘ (algebraMap k T ∘ u) = ((algebraMap F K).comp ψ) ∘ u :=
    funext fun i => hχ (u i)
  refine scalarOrdinary_splitProfile (splitCentralFraction (ι := ξ) ρ) χ _ _ A Q hSquare ?_
  rw [hConst u, hConst v, ← hDelta]
  exact hOut

private theorem scalarFullUnits {S₂ E : Type*} [DivisionRing S₂] [DivisionRing E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : Matrix m m (Laur S₂)) (Z : Matrix n n (Laur D)) (P : Matrix p p (Laur E))
    {a b : ℕ} {d : WithTop ℤ} (hA : IsUnit A)
    (hOrd : detOrder A = scaleDetOrder (a * b) d) (hZ : detOrder Z = d)
    (hP : detOrder P = scaleDetOrder a (detOrder Z)) : IsUnit Z ∧ IsUnit P := by
  have hδ : d ≠ ⊤ := by
    intro hz
    have hTop : detOrder A = ⊤ := hOrd.trans (congrArg (scaleDetOrder (a * b)) hz)
    exact detOrder_eq_top_iff.mp hTop hA
  have hZUnit : IsUnit Z := by
    by_contra hn
    exact hδ (hZ.symm.trans (detOrder_eq_top_iff.mpr hn))
  obtain ⟨dZ, hd⟩ := exists_isOrdDet hZUnit
  refine ⟨hZUnit, ?_⟩
  by_contra hp
  have he := (detOrder_eq_top_iff.mpr hp).symm.trans
    (hP.trans (congrArg (scaleDetOrder a) (detOrder_eq_finite hd)))
  exact WithTop.top_ne_coe he

attribute [local irreducible] scalarOrdinarySquare activeXCoeffs letterPencilLaur letterTensorLaur
  scalarCentralTuple laurRegularFlat

/-- A central active fullness certificate and an ordinary coefficient embedding
transfer the determinant and every inverse output to generic tensors. -/
theorem scalarOrdinary_of_activeData (ha : 0 < a) (hb : 0 < b)
    (ρ : D →+* Matrix (Fin b) (Fin b) F) (ψ : k →+* F)
    (hφ : ∀ x, ρ (algebraMap k D x) = Matrix.scalar (Fin b) (ψ x))
    (χ : T →+* K) (hχ : ∀ x, χ (algebraMap k T x) = algebraMap F K (ψ x))
    (Y : Fin r → D) (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k)
    (cost : Fin g ⊕ Fin r → ℤ)
    (hMapped : (scalarOrdinarySquare C cost a b).map (mapL χ) =
      twoGroupTensorLaur (fun l => (OrderPrice.valuedCoefficients C cost l).map
        (mapL ((algebraMap F K).comp ψ))) (genMatrix F g a)
        (fun j => (ρ (Y j)).map (algebraMap F K)))
    (hCompare : ∀ {t : ℕ}, t ≤ s + 1 →
      ∀ A : Option (Fin g ⊕ Fin r) → Matrix (Fin t) (Fin t) (Laur k),
        detOrder (letterPencilLaur (activeXCoeffs A Y)) = detOrder (twoGroupPencilLaur A))
    (hFull : PreservesFullness (foldedFractionConst (ι := ξ)) (scalarCentralTuple D g a) bound)
    (hs : s + 1 ≤ bound) : ScalarOrdinaryAgreement C cost a b := by
  let ρ' := splitCentralFraction (ι := ξ) ρ
  let W := OrderPrice.valuedCoefficients C cost
  let Z := letterPencilLaur (activeXCoeffs W Y)
  let P := letterTensorLaur foldedFractionConst (activeXCoeffs W Y) (scalarCentralTuple D g a)
  let δ := detOrder (twoGroupCostedPencil C cost)
  let e := scalarSplitIndex (Fin s) (Fin b) a
  have hZ : detOrder Z = δ :=
    (hCompare (Nat.le_succ s) W).trans
        (congrArg detOrder (OrderPrice.twoGroupPencilLaur_valued C cost))
  have hSizeS : Fintype.card (Fin s) ≤ bound := by
    rw [Fintype.card_fin]
    exact (Nat.le_succ s).trans hs
  have hP : detOrder P = scaleDetOrder a (detOrder Z) :=
    detOrder_letterTensorLaur_of_fullness foldedFractionConst (scalarCentralTuple D g a)
      ha scalarCentralTuple_comm hFull hSizeS _
  have hSq : (scalarOrdinarySquare C cost a b).map (mapL χ) =
      (laurRegularFlat ρ' P).submatrix e e :=
    hMapped.trans (scalarCentralTensor_activeX ρ ψ hφ W Y).symm
  have hOrd : detOrder (scalarOrdinarySquare C cost a b) = scaleDetOrder (a * b) δ :=
    scalarOrdinary_splitDet hb ρ' χ C cost P hSq δ (hP.trans (congrArg (scaleDetOrder a) hZ))
  refine ⟨hOrd, ?_⟩
  intro u v A hA
  have hUnit : IsUnit (scalarOrdinarySquare C cost a b) := hA ▸ A.isUnit
  obtain ⟨⟨J, hJ⟩, ⟨Q, hQ⟩⟩ :=
      scalarFullUnits (scalarOrdinarySquare C cost a b) Z P hUnit hOrd hZ hP
  have hEval : A.val.map (mapL χ) = (laurRegularFlat ρ' Q.val).submatrix e e :=
    (congrArg (fun X => X.map (mapL χ)) hA).trans
      (hSq.trans (congrArg (fun X => (laurRegularFlat ρ' X).submatrix e e) hQ.symm))
  exact scalarOrdinary_profile_of_activeData (a := a) (b := b) (bound := bound)
    ρ ψ hφ χ hχ Y C cost hCompare hFull hs u v J hJ Q hQ A hEval

end Active

end

end Counting.FixedJoin
