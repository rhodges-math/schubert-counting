module

public import SchubertCounting.Paper.CountingLetterRankMinimum
public import SchubertCounting.Paper.CountingRankEvalDomainGeneric

/-! # Ordinary and generic two-group tensor pencils

At a tensor point each letter acts only on its own matrix factor. A constant
point with a full pencil witnesses a nonzero determinant polynomial in the
generic matrix entries.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields

noncomputable section

variable {k R S ι κ n : Type*} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Fintype ι] [Fintype κ] {a b : ℕ}

/-- A tensor substitution on both groups, acting on the product of the two factor indices. -/
def tensorLetters (X : ι → Matrix (Fin a) (Fin a) R) (Y : κ → Matrix (Fin b) (Fin b) R) :
    (ι ⊕ κ) → Matrix (Fin b × Fin a) (Fin b × Fin a) R
  | Sum.inl i => fun p q => (1 : Matrix (Fin b) (Fin b) R) p.1 q.1 * X i p.2 q.2
  | Sum.inr j => fun p q => Y j p.1 q.1 * (1 : Matrix (Fin a) (Fin a) R) p.2 q.2

/-- The flattened ordinary pencil, putting the last-group factor first in the copy indices. -/
def twoGroupTensorOrd (C : Option (ι ⊕ κ) → Matrix n n k)
    (X : ι → Matrix (Fin a) (Fin a) R) (Y : κ → Matrix (Fin b) (Fin b) R) :
    Matrix ((n × Fin b) × Fin a) ((n × Fin b) × Fin a) R :=
  let e : (n × Fin b) × Fin a ≃ n × (Fin b × Fin a) := Equiv.prodAssoc _ _ _
  (flatMat (evalPencilR C (tensorLetters X Y))).submatrix e e

/-- The entries of the two-group tensor pencil. -/
theorem twoGroupTensorOrd_apply (C : Option (ι ⊕ κ) → Matrix n n k)
    (X : ι → Matrix (Fin a) (Fin a) R) (Y : κ → Matrix (Fin b) (Fin b) R)
    (p q : (n × Fin b) × Fin a) :
    twoGroupTensorOrd C X Y p q =
      ∑ j, algebraMap k R (C j p.1.1 q.1.1) * optLetter (tensorLetters X Y) j (p.1.2, p.2)
        (q.1.2, q.2) := by
  simp only [twoGroupTensorOrd, Matrix.submatrix_apply, Equiv.prodAssoc_apply, flatMat,
    evalPencilR_apply, Matrix.sum_apply, algebraMap_eq_diagonal, Matrix.diagonal_mul,
    Pi.algebraMap_apply]

/-- Scalar homomorphisms commute with evaluating an ordinary tensor pencil. -/
theorem twoGroupTensorOrd_map (C : Option (ι ⊕ κ) → Matrix n n k)
    (X : ι → Matrix (Fin a) (Fin a) R) (Y : κ → Matrix (Fin b) (Fin b) R)
    (φ : R →+* S) (hφ : ∀ c : k, φ (algebraMap k R c) = algebraMap k S c) :
    (twoGroupTensorOrd C X Y).map φ =
      twoGroupTensorOrd C (fun i => (X i).map φ) (fun j => (Y j).map φ) := by
  refine Matrix.ext fun p q => ?_
  rw [Matrix.map_apply, twoGroupTensorOrd_apply, twoGroupTensorOrd_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, hφ]
  congr 1
  rcases i with - | (i | i) <;> simp [optLetter, tensorLetters, Matrix.one_apply, apply_ite φ]

variable {K : Type*} [Field K] [Algebra k K]

/-- A constant Laurent pencil evaluated by the Laurent tensor calculus is the embedding of the
ordinary tensor pencil. -/
theorem twoGroupTensorLaur_C (C : Option (ι ⊕ κ) → Matrix n n k)
    (X : ι → Matrix (Fin a) (Fin a) K) (Y : κ → Matrix (Fin b) (Fin b) K) :
    twoGroupTensorLaur (fun j => (C j).map (MNSeries.C.comp (algebraMap k K))) X Y =
      (twoGroupTensorOrd C X Y).map MNSeries.C := by
  have hId (x : Laur K) : mapL (RingHom.id K) x = x := laur_ext fun _ => rfl
  refine Matrix.ext fun p q => ?_
  rw [Matrix.map_apply, twoGroupTensorOrd_apply]
  simp only [twoGroupTensorLaur, firstGroupCoeffsAt, letterTensorLaur, divisionPencilTensor,
    Fintype.sum_option, Fintype.sum_sum_type, optLetter, Option.elim, Option.map_none,
    Option.map_some,
    tensorLetters, Matrix.map_apply, RingHom.comp_apply, hId, map_add, map_sum, map_mul]
  simp only [Matrix.one_apply, Prod.ext_iff, apply_ite MNSeries.C, map_one, map_zero]
  by_cases hb : p.1.2 = q.1.2 <;> by_cases ha : p.2 = q.2 <;> simp [hb, ha]
  abel

/-- The independent entry labels for generic tensor matrices. -/
abbrev TensorVars (ι κ : Type*) (a b : ℕ) :=
  (ι × Fin a × Fin a) ⊕ (κ × Fin b × Fin b)

/-- The field of rational functions in the generic tensor entries. -/
abbrev TensorGenField (k ι κ : Type*) [Field k] (a b : ℕ) :=
  FractionRing (MvPolynomial (TensorVars ι κ a b) k)

/-- A matrix with independent polynomial entries for a first-group letter. -/
def tensorPolyFirst (k ι κ : Type*) [Field k] (a b : ℕ) (i : ι) :
    Matrix (Fin a) (Fin a) (MvPolynomial (TensorVars ι κ a b) k) :=
  fun p q => MvPolynomial.X (Sum.inl (i, p, q))

/-- A matrix with independent polynomial entries for a second-group letter. -/
def tensorPolySecond (k ι κ : Type*) [Field k] (a b : ℕ) (j : κ) :
    Matrix (Fin b) (Fin b) (MvPolynomial (TensorVars ι κ a b) k) :=
  fun p q => MvPolynomial.X (Sum.inr (j, p, q))

/-- The two groups of generic matrices, indexed by their letter. -/
def tensorGenericLetters (k ι κ : Type*) [Field k] (a b : ℕ) :
    (ι ⊕ κ) → Matrix (Fin b × Fin a) (Fin b × Fin a) (TensorGenField k ι κ a b) :=
  tensorLetters (fun i => (tensorPolyFirst k ι κ a b i).map (algebraMap _ _))
    (fun j => (tensorPolySecond k ι κ a b j).map (algebraMap _ _))

variable [Fintype n] [DecidableEq n]

/-- Any full ordinary evaluation gives a full generic evaluation with the same two factor sizes. -/
theorem isUnit_tensor_generic (C : Option (ι ⊕ κ) → Matrix n n k)
    (X : ι → Matrix (Fin a) (Fin a) K) (Y : κ → Matrix (Fin b) (Fin b) K)
    (hZ : IsUnit (twoGroupTensorOrd C X Y)) :
    IsUnit (flatMat (evalPencilR C (tensorGenericLetters k ι κ a b))) := by
  let R := MvPolynomial (TensorVars ι κ a b) k
  let L := TensorGenField k ι κ a b
  let x := tensorPolyFirst k ι κ a b
  let y := tensorPolySecond k ι κ a b
  let B := twoGroupTensorOrd C x y
  let U : TensorVars ι κ a b → K := fun
    | Sum.inl (i, p, q) => X i p q
    | Sum.inr (j, p, q) => Y j p q
  let φ : R →+* K := (MvPolynomial.aeval (R := k) U).toRingHom
  have hs : B.map φ = twoGroupTensorOrd C X Y := by
    rw [twoGroupTensorOrd_map _ _ _ φ fun c => (MvPolynomial.aeval _).commutes c]
    congr 1
    · funext i
      exact Matrix.ext fun p q => MvPolynomial.aeval_X U (Sum.inl (i, p, q))
    · funext j
      exact Matrix.ext fun p q => MvPolynomial.aeval_X U (Sum.inr (j, p, q))
  have hn : B.det ≠ 0 := by
    intro hz
    have he : φ B.det ≠ 0 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hs]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hZ).ne_zero
    exact he (by rw [hz, map_zero])
  have hmap : IsUnit (B.map (algebraMap R L)) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr fun h => hn ((injective_iff_map_eq_zero _).mp
      (IsFractionRing.injective R L) _ h)
  rw [twoGroupTensorOrd_map _ _ _ (algebraMap R L)
    (fun c => (IsScalarTower.algebraMap_apply k R L c).symm)] at hmap
  let e : (n × Fin b) × Fin a ≃ n × (Fin b × Fin a) := Equiv.prodAssoc _ _ _
  change IsUnit ((flatMat (evalPencilR C (tensorGenericLetters k ι κ a b))).submatrix e e) at hmap
  exact (MulEquiv.isUnit_map (Matrix.reindexRingEquiv L e.symm)).mp hmap

end

end Counting
