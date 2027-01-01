module

public import SchubertCounting.Paper.CountingFixedJoinScalarCentralGeneric
public import SchubertCounting.Paper.CountingFixedJoinWitnessSplit
public import SchubertCounting.Paper.CountingFixedJoinProductXPassive

/-! # Splitting and reindexing the Laurent pencil at the generic central tuple -/

@[expose] public section

namespace Counting.FixedJoin

open CentralMultivar GaussSeries Matrix SkewFields

noncomputable section

attribute [local instance] scalarCoordinateOrder scalarCoordinateWF

variable {D F : Type} {J m n : Type*} [DivisionRing D] [Field F] [Fintype J] [DecidableEq J]
  {g a b : ℕ}

local notation "V" => FoldedPassiveVar g a
local notation "R" => RationalVarField F V

private theorem scalarSplitSeries_C (ρ : D →+* Matrix J J F) (x : D) :
    splitSeriesHom ρ (MNSeries.C x : Laur D) = (ρ x).map MNSeries.C := by
  refine Matrix.ext fun i j => laur_ext fun t => ?_
  change ρ (coeffL (MNSeries.C x : Laur D) t) i j = coeffL (MNSeries.C (ρ x i j)) t
  by_cases ht : t = 0 <;> simp [coeffL_C, ht]

private theorem scalarSplitSeries_extend (ρ : D →+* Matrix J J F) (x : Laur D) :
    splitSeriesHom (splitCentralFraction (ι := V) ρ) (mapL foldedFractionConst x) =
      (splitSeriesHom ρ x).map (mapL (algebraMap F R)) := by
  refine Matrix.ext fun i j => laur_ext fun t => ?_
  change splitCentralFraction (ι := V) ρ (coeffL (mapL foldedFractionConst x) t) i j =
    coeffL (mapL (algebraMap F R) (splitSeriesHom ρ x i j)) t
  rw [coeffL_mapL, coeffL_mapL, foldedFraction_split_const, Matrix.map_apply]
  rfl

private theorem scalarMapL_id {K : Type*} [DivisionRing K] (u : Laur K) :
    mapL (RingHom.id K) u = u := laur_ext fun _ => rfl

/-- Splitting the central generic matrix over the coefficient division ring gives
the corresponding ordinary tensor of the split coefficients. -/
theorem scalarCentralTensor_split (ρ : D →+* Matrix J J F)
    (C : Option (Fin g) → Matrix m n (Laur D)) :
    (laurRegularFlat (splitCentralFraction (ι := V) ρ)
      (letterTensorLaur foldedFractionConst C (scalarCentralTuple D g a))).submatrix
        (scalarSplitIndex m J a) (scalarSplitIndex n J a) =
      letterTensorLaur (RingHom.id R)
          (fun l => (laurRegularFlat ρ (C l)).map (mapL (algebraMap F R)))
        (splitGenericTuple (k := F) (h := a) (ι := Fin g)) := by
  refine Matrix.ext fun ⟨⟨i, p⟩, x⟩ ⟨⟨j, q⟩, y⟩ => ?_
  change splitSeriesHom (splitCentralFraction (ι := V) ρ)
    (∑ l, mapL foldedFractionConst (C l i j) * MNSeries.C (scalarCentralTuple D g a l x y)) p q =
    ∑ l, mapL (RingHom.id R) (mapL (algebraMap F R) (splitSeriesHom ρ (C l i j) p q)) *
      MNSeries.C (splitGenericTuple (k := F) (h := a) (ι := Fin g) l x y)
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, scalarSplitSeries_extend, scalarSplitSeries_C,
      scalarCentralTuple_split, scalarMapL_id]
  have hDiag (z : R) : (Matrix.scalar J z).map (MNSeries.C : R →+* Laur R) =
      Matrix.scalar J (MNSeries.C z) := by
    refine Matrix.ext fun p q => ?_
    by_cases h : p = q <;> simp [Matrix.scalar_apply, h]
  rw [hDiag, Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.map_apply]

/-- Copying an endpoint and splitting it commute after the common index permutation. -/
theorem scalarRegularFlat_kron (ρ : D →+* Matrix J J F) (U : Matrix m n (Laur D)) :
    (laurRegularFlat ρ (rankKronR (h := a) U)).submatrix
      (scalarSplitIndex m J a) (scalarSplitIndex n J a) =
    rankKronR (h := a) (laurRegularFlat ρ U) := by
  refine Matrix.ext fun ⟨⟨i, p⟩, x⟩ ⟨⟨j, q⟩, y⟩ => ?_
  change splitSeriesHom ρ (if x = y then U i j else 0) p q =
    if x = y then splitSeriesHom ρ (U i j) p q else 0
  by_cases h : x = y <;> simp [h]

/-- A coefficient homomorphism commutes with copying a constant endpoint. -/
theorem scalarKron_map {E S : Type*} [DivisionRing E] [DivisionRing S] (f : E →+* S)
    (U : Matrix m n E) : (rankKronR (h := a) U).map f = rankKronR (U.map f) := by
  refine Matrix.ext fun ⟨i, p⟩ ⟨j, q⟩ => ?_
  by_cases h : p = q <;> simp [rankKronR, h]

private theorem scalarLetterTensor_map {K L : Type*} [Field K] [Field L]
    (f : K →+* L) {ι : Type*} [Fintype ι]
    (C : Option ι → Matrix m n (Laur K)) (Y : Option ι → Matrix (Fin a) (Fin a) K) :
    (letterTensorLaur (RingHom.id K) C Y).map (mapL f) =
      letterTensorLaur (RingHom.id L) (fun l => (C l).map (mapL f)) (fun l => (Y l).map f) := by
  refine Matrix.ext fun p q => ?_
  simp only [letterTensorLaur, divisionPencilTensor, Matrix.map_apply, map_sum, map_mul,
    mapL_C, scalarMapL_id]

private theorem scalarOptLetter_map {K L : Type*} [Field K] [Field L]
    (f : K →+* L) {ι : Type*} (Y : ι → Matrix (Fin a) (Fin a) K) (l : Option ι) :
    (optLetter Y l).map f = optLetter (fun j => (Y j).map f) l := by
  cases l
  · exact f.mapMatrix.map_one
  · rfl

/-- Changing the coefficient field commutes with ordinary two-group Laurent evaluation. -/
theorem scalarTwoGroupTensor_map {K L : Type*} [Field K] [Field L]
    (f : K →+* L) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Option (ι ⊕ κ) → Matrix m n (Laur K))
    (X : ι → Matrix (Fin a) (Fin a) K) (Y : κ → Matrix (Fin b) (Fin b) K) :
    (twoGroupTensorLaur C X Y).map (mapL f) =
      twoGroupTensorLaur (fun l => (C l).map (mapL f)) (fun l => (X l).map f)
          (fun l => (Y l).map f) := by
  unfold twoGroupTensorLaur
  rw [scalarLetterTensor_map]
  congr 1
  · funext l
    cases l with
    | none =>
        change (letterTensorLaur (RingHom.id K) (fun j => C (j.map Sum.inr)) (optLetter Y)).map
          (mapL f) = _
        rw [scalarLetterTensor_map, funext (scalarOptLetter_map f Y)]
        rfl
    | some l =>
        refine Matrix.ext fun i j => ?_
        change mapL f (C (some (Sum.inl l)) i.1 j.1 * MNSeries.C
          ((1 : Matrix (Fin b) (Fin b) K) i.2 j.2)) =
          mapL f (C (some (Sum.inl l)) i.1 j.1) * MNSeries.C
            ((1 : Matrix (Fin b) (Fin b) L) i.2 j.2)
        rw [map_mul, mapL_C]
        by_cases h : i.2 = j.2 <;> simp [Matrix.one_apply, h]
  · exact funext (scalarOptLetter_map f X)

/-- Splitting the active coefficient pencil gives the first-group coefficients in
the ordinary evaluation with the passive coordinates already substituted. -/
theorem scalarSplit_activeCoeffs {k : Type} [Field k] [Algebra k D] {r s : ℕ}
    (ρ : D →+* Matrix (Fin b) (Fin b) F) (ψ : k →+* F)
    (hφ : ∀ x, ρ (algebraMap k D x) = Matrix.scalar (Fin b) (ψ x))
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) (Laur k)) (Y : Fin r → D) :
    (fun l => laurRegularFlat ρ (activeXCoeffs C Y l)) =
      firstGroupCoeffsAt (fun l => (C l).map (mapL ψ)) (fun j => ρ (Y j)) := by
  funext l
  cases l with
  | none =>
      change laurRegularFlat ρ (evalDivisionPencil (mapL (algebraMap k D))
        (fun l => C (l.map Sum.inr)) (fun l => MNSeries.C (Y l))) = _
      rw [laurRegularFlat_evalDivisionPencil ρ (algebraMap k D) ψ hφ]
      refine Matrix.ext fun p q => ?_
      simp only [firstGroupCoeffsAt, letterTensorLaur, divisionPencilTensor,
          Matrix.map_apply, scalarMapL_id]
  | some l =>
      change laurRegularFlat ρ ((C (some (Sum.inl l))).map (mapL (algebraMap k D))) = _
      rw [laurRegularFlat_mapL_scalar ρ (algebraMap k D) ψ hφ]
      refine Matrix.ext fun i j => ?_
      by_cases h : i.2 = j.2 <;> simp [rankKronR, firstGroupCoeffsAt, Matrix.one_apply, h]

/-- Coordinatewise Laurent coefficient embedding preserves multiplication and
composes with any other coefficient embedding. -/
theorem scalarMapL_comp {A B C : Type*} [DivisionRing A] [DivisionRing B] [DivisionRing C]
    (f : A →+* B) (g : B →+* C) :
    (mapL g).comp (mapL f) = mapL (g.comp f) := by
  exact RingHom.ext fun x => laur_ext fun j => by
    simp only [RingHom.comp_apply, coeffL_mapL]

/-- The generic active pencil, split and reindexed, is the ordinary
two-group tensor over the nested coefficient field. -/
theorem scalarCentralTensor_activeX {k : Type} [Field k] [Algebra k D] {r s : ℕ}
    (ρ : D →+* Matrix (Fin b) (Fin b) F) (ψ : k →+* F)
    (hφ : ∀ x, ρ (algebraMap k D x) = Matrix.scalar (Fin b) (ψ x))
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) (Laur k)) (Y : Fin r → D) :
    (laurRegularFlat (splitCentralFraction (ι := V) ρ)
      (letterTensorLaur foldedFractionConst (activeXCoeffs C Y)
          (scalarCentralTuple D g a))).submatrix
        (scalarSplitIndex (Fin s) (Fin b) a) (scalarSplitIndex (Fin s) (Fin b) a) =
      twoGroupTensorLaur (fun l => (C l).map (mapL ((algebraMap F R).comp ψ))) (genMatrix F g a)
        (fun j => (ρ (Y j)).map (algebraMap F R)) := by
  rw [scalarCentralTensor_split]
  have hFirst (l : Option (Fin g)) : laurRegularFlat ρ (activeXCoeffs C Y l) =
      firstGroupCoeffsAt (fun l => (C l).map (mapL ψ)) (fun j => ρ (Y j)) l :=
    congrFun (scalarSplit_activeCoeffs ρ ψ hφ C Y) l
  simp_rw [hFirst]
  have hMap (l : Option (Fin g)) :
      (firstGroupCoeffsAt (fun l => (C l).map (mapL ψ)) (fun j => ρ (Y j)) l).map
        (mapL (algebraMap F R)) =
      firstGroupCoeffsAt (fun l => (C l).map (mapL ((algebraMap F R).comp ψ)))
        (fun j => (ρ (Y j)).map (algebraMap F R)) l := by
    cases l with
    | none =>
        change (letterTensorLaur (RingHom.id F) (fun j => (C (j.map Sum.inr)).map (mapL ψ))
          (optLetter (fun j => ρ (Y j)))).map (mapL (algebraMap F R)) = _
        rw [scalarLetterTensor_map, funext (scalarOptLetter_map (algebraMap F R) _)]
        congr 1
    | some l =>
        refine Matrix.ext fun i j => ?_
        let c := C (some (Sum.inl l)) i.1 j.1
        change mapL (algebraMap F R) (mapL ψ c *
          MNSeries.C ((1 : Matrix (Fin b) (Fin b) F) i.2 j.2)) =
          mapL ((algebraMap F R).comp ψ) c * MNSeries.C
            ((1 : Matrix (Fin b) (Fin b) R) i.2 j.2)
        have hC : mapL (algebraMap F R) (mapL ψ c) = mapL ((algebraMap F R).comp ψ) c :=
          RingHom.congr_fun (scalarMapL_comp ψ (algebraMap F R)) c
        rw [map_mul, mapL_C, hC]
        by_cases h : i.2 = j.2 <;> simp [Matrix.one_apply, h]
  exact congrArg (fun C => letterTensorLaur (RingHom.id R) C splitGenericTuple) (funext hMap)

end

end Counting.FixedJoin
