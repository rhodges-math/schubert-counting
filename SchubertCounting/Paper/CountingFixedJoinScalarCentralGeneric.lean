module

public import SchubertCounting.Paper.CountingUniversalTuplePassiveGeneric
public import SchubertCounting.Paper.CountingFixedJoinSplitFullness
public import SchubertCounting.Paper.CountingFixedJoinScalarProfile
public import SchubertCounting.Paper.CountingLetterRankFlatRank

/-! # Central generic active tuples before and after splitting -/

@[expose] public section

namespace Counting.FixedJoin

open CentralMultivar GaussSeries Matrix MvPolynomial SkewFields

noncomputable section

/-- Use the finite coordinate enumeration for the refinement of the Gauss order. -/
@[instance_reducible] def scalarCoordinateOrder (g n : ℕ) :
    LinearOrder (FoldedPassiveVar g n) :=
  LinearOrder.lift' (Fintype.equivFin (FoldedPassiveVar g n))
    (Fintype.equivFin (FoldedPassiveVar g n)).injective

/-- The coordinate order is well founded. -/
theorem scalarCoordinateWF (g n : ℕ) :
    @WellFoundedLT (FoldedPassiveVar g n) (scalarCoordinateOrder g n).toLT :=
  @Finite.to_wellFoundedLT _ inferInstance (scalarCoordinateOrder g n).toPartialOrder.toPreorder

attribute [local instance] scalarCoordinateOrder scalarCoordinateWF

variable {D F J : Type*} [DivisionRing D] [Field F] [Fintype J] [DecidableEq J]
  {g a h bound : ℕ}

local notation "V" => FoldedPassiveVar g a
local notation "R" => RationalVarField F V

/-- The independent active entries lie in the center of the fraction extension. -/
def scalarCentralTuple (D : Type*) [DivisionRing D] (g a : ℕ) :
    Option (Fin g) → Matrix (Fin a) (Fin a) (Frac D (FoldedPassiveVar g a)) :=
  optLetter fun i => Matrix.of fun p q =>
    ofPoly (AddMonoidAlgebra.single (Finsupp.single (i, p, q) 1) 1)

/-- The constant member of the central tuple is the identity. -/
theorem scalarCentralTuple_none :
    scalarCentralTuple D g a none = 1 := rfl

/-- The entries of the central tuple commute with the constants. -/
theorem scalarCentralTuple_comm (i : Option (Fin g)) (p q : Fin a) (c : D) :
    Commute (scalarCentralTuple D g a i p q) (foldedFractionConst (ι := V) c) := by
  cases i with
  | none =>
      by_cases h : p = q
      · simp [scalarCentralTuple, optLetter, h]
      · simp [scalarCentralTuple, optLetter, h]
  | some i =>
      let e := Finsupp.single (i, p, q) 1
      change ofPoly (AddMonoidAlgebra.single e (1 : D)) *
          ofPoly (AddMonoidAlgebra.single 0 c) =
        ofPoly (AddMonoidAlgebra.single 0 c) * ofPoly (AddMonoidAlgebra.single e 1)
      rw [← map_mul, ← map_mul, AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.single_mul_single]
      simp

/-- The central coordinates split to independent scalar entries. -/
theorem scalarCentralTuple_split (ρ : D →+* Matrix J J F)
    (i : Option (Fin g)) (p q : Fin a) :
    splitCentralFraction (ι := V) ρ (scalarCentralTuple D g a i p q) =
      Matrix.scalar J (splitGenericTuple (k := F) (h := a) (ι := Fin g) i p q) := by
  cases i with
  | none =>
      by_cases h : p = q
      · simp [scalarCentralTuple, splitGenericTuple, optLetter, h]
      · simp [scalarCentralTuple, splitGenericTuple, optLetter, h]
  | some i =>
      let e : V →₀ ℕ := Finsupp.single (i, p, q) 1
      refine Matrix.ext fun u v => ?_
      change splitCentralFraction ρ (ofPoly (AddMonoidAlgebra.single e 1)) u v =
        Matrix.scalar J (algebraMap (MvPolynomial V F) R (X (i, p, q))) u v
      rw [splitCentralFraction_ofPoly, splitCentralPolynomial, RingHom.comp_apply,
        RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
            AddMonoidAlgebra.mapRingHom_single,
        OrderPrice.splitTensorPolynomial_single, map_one, Matrix.scalar_apply,
            Matrix.diagonal_apply]
      by_cases h : u = v <;> simp [h, e, Matrix.one_apply, MvPolynomial.X]

/-- Put the passive split index before the active index. -/
def scalarSplitIndex (n J : Type*) (a : ℕ) : ((n × J) × Fin a) ≃ ((n × Fin a) × J) :=
  (Equiv.prodAssoc n J (Fin a)).trans
    ((Equiv.prodCongr (Equiv.refl n) (Equiv.prodComm J (Fin a))).trans
      (Equiv.prodAssoc n (Fin a) J).symm)

private theorem splitCoeffs_groundGeneric (ρ : D →+* Matrix J J F) {t : ℕ}
    (C : Option (Fin g) → Matrix (Fin t) (Fin t) D) :
    (splitCoeffs (splitCentralFraction (ι := V) ρ)
      (divisionPencilTensor foldedFractionConst C (scalarCentralTuple D g a))).submatrix
        (scalarSplitIndex (Fin t) J a) (scalarSplitIndex (Fin t) J a) =
      flatMat (evalPencilR (fun i => splitCoeffs ρ (C i)) (genMatrix F g a)) := by
  refine Matrix.ext fun ⟨⟨i, p⟩, x⟩ ⟨⟨j, q⟩, y⟩ => ?_
  rw [flatMat_evalPencilR_apply]
  change splitCentralFraction (ι := V) ρ
      (∑ l, foldedFractionConst (C l i j) * scalarCentralTuple D g a l x y) p q =
    ∑ l, algebraMap F R (ρ (C l i j) p q) * optLetter (genMatrix F g a) l x y
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, foldedFraction_split_const, scalarCentralTuple_split, Matrix.scalar_apply,
    Matrix.mul_diagonal, Matrix.map_apply]
  rfl

private theorem splitCoeffs_reflectsUnit [Nonempty J] {K : Type*} [Field K]
    {E : Type*} [DivisionRing E] (ρ : E →+* Matrix J J K)
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n E}
    (h : IsUnit (splitCoeffs ρ A)) : IsUnit A := by
  have hRank := rightRank_add_rightNullity (splitCoeffs ρ A)
  rw [(isUnit_iff_rightNullity_eq_zero _).mp h, add_zero, splitCoeffs, rightRank_flatMat_map_eq,
    Fintype.card_prod] at hRank
  have hA := Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := J)) hRank
  have hNull := rightRank_add_rightNullity A
  rw [hA] at hNull
  exact (isUnit_iff_rightNullity_eq_zero _).mpr (by omega)

/-- Every multiple of the fixed active size preserves fullness over the division
ring after adjoining the independent central coordinates. -/
theorem scalarCentralTuple_preservesFullness [Nonempty J]
    (ρ : D →+* Matrix J J F) (X₀ : Fin g → Matrix (Fin h) (Fin h) F)
    (hX : SplitPreservesFullness ρ (optLetter X₀) bound) (u : ℕ) :
    PreservesFullness (foldedFractionConst (ι := FoldedPassiveVar g (h * u)))
      (scalarCentralTuple D g (h * u)) bound := by
  intro t ht C hC
  let e := scalarSplitIndex (Fin t) J (h * u)
  have hGeneric := foldedSplit_generic_multiples ρ X₀ hX ht C hC u
  rw [← splitCoeffs_groundGeneric] at hGeneric
  exact splitCoeffs_reflectsUnit (splitCentralFraction (ι := FoldedPassiveVar g (h * u)) ρ)
    ((MulEquiv.isUnit_map (Matrix.reindexRingEquiv (RationalVarField F (FoldedPassiveVar g (h * u)))
        e.symm)).mp hGeneric)

end

end Counting.FixedJoin
