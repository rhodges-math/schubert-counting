module

public import SchubertCounting.Paper.CountingPerturbConjRich
public import SchubertCounting.Paper.CountingIndependenceMap
public import SchubertCounting.SchubertIntersections.CellCoordinates
public import SchubertCounting.SchubertIntersections.ForMathlib.MatrixMapInverse
public import Mathlib.RingTheory.FiniteType

/-! # The open type-A Richardson intersection as an affine equalizer -/

@[expose] public section

namespace Counting

open AlgebraicGeometry FlagVarieties Matrix MvPolynomial SchubertIntersections
open scoped Matrix

noncomputable section

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "Rev" => (Fin.revPerm : Equiv.Perm (Fin n))

/-- The two coordinate lists of the ordinary and opposite affine cells. -/
abbrev RichardsonCellIndex (a z : Equiv.Perm (Fin n)) :=
  CellIndex a ⊕ CellIndex (Rev * z)

/-- The normalized frame from the ordinary affine cell. -/
def richardsonCellFirst {A : Type*} [CommRing A] (a z : Equiv.Perm (Fin n))
    (q : RichardsonCellIndex a z → A) : Mat A :=
  cellMatrix a (q ∘ Sum.inl)

/-- The normalized frame from the opposite affine cell, expressed in the same basis. -/
def richardsonCellSecond {A : Type*} [CommRing A] (a z : Equiv.Perm (Fin n))
    (q : RichardsonCellIndex a z → A) : Mat A :=
  permBlock Rev * cellMatrix (Rev * z) (q ∘ Sum.inr)

/-- The first matrix of a Richardson cell point is invertible. -/
theorem richardsonCellFirst_det_isUnit {A : Type*} [CommRing A] (a z : Equiv.Perm (Fin n))
    (q : RichardsonCellIndex a z → A) : IsUnit (richardsonCellFirst a z q).det :=
  cellMatrix_isUnit_det a _

/-- The second frame has permutation pivot (z), with an explicit lower unitriangular factor. -/
theorem richardsonCellSecond_eq_perm_mul {A : Type*} [CommRing A] (a z : Equiv.Perm (Fin n))
    (q : RichardsonCellIndex a z → A) :
    richardsonCellSecond a z q = permBlock z * cellLower (Rev * z) (q ∘ Sum.inr) := by
  change permBlock Rev * (permBlock (Rev * z) * cellLower (Rev * z) (q ∘ Sum.inr)) = _
  rw [← Matrix.mul_assoc, permBlock_mul]
  congr 2
  rw [← mul_assoc, show Rev * Rev = 1 from Equiv.ext fun i => Fin.rev_rev i, one_mul]

/-- The second matrix of a Richardson cell point is invertible. -/
theorem richardsonCellSecond_det_isUnit {A : Type*} [CommRing A] (a z : Equiv.Perm (Fin n))
    (q : RichardsonCellIndex a z → A) : IsUnit (richardsonCellSecond a z q).det := by
  rw [richardsonCellSecond_eq_perm_mul]
  exact isUnit_det_perm_mul z (cellLower_isLowerUnitriangular (Rev * z) _)

/-- The relative change of frames in the affine equalizer of the two cells. -/
def richardsonCellRelative {A : Type*} [CommRing A] (a z : Equiv.Perm (Fin n))
    (q : RichardsonCellIndex a z → A) : Mat A :=
  (richardsonCellFirst a z q)⁻¹ * richardsonCellSecond a z q

/-- The relative frame is upper triangular exactly when the two flags agree. -/
theorem richardsonCellRelative_iff_flags {A : Type*} [CommRing A] (a z : Equiv.Perm (Fin n))
    (q : RichardsonCellIndex a z → A) :
    (richardsonCellRelative a z q).IsUpperTriangular ↔
      matrixFlag (richardsonCellFirst a z q) (richardsonCellFirst_det_isUnit a z q) =
        matrixFlag (richardsonCellSecond a z q) (richardsonCellSecond_det_isUnit a z q) :=
  (matrixFlag_eq_iff _ _ _ _).symm

/-- The first matrix commutes with ring homomorphisms. -/
theorem richardsonCellFirst_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (a z : Equiv.Perm (Fin n)) (q : RichardsonCellIndex a z → A) :
    (richardsonCellFirst a z q).map f = richardsonCellFirst a z (f ∘ q) :=
  map_cellMatrix a (q ∘ Sum.inl) f

/-- The second matrix commutes with ring homomorphisms. -/
theorem richardsonCellSecond_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (a z : Equiv.Perm (Fin n)) (q : RichardsonCellIndex a z → A) :
    (richardsonCellSecond a z q).map f = richardsonCellSecond a z (f ∘ q) := by
  unfold richardsonCellSecond
  rw [Matrix.map_mul, permBlock_map_hom, map_cellMatrix]
  rfl

/-- The relative matrix commutes with ring homomorphisms. -/
theorem richardsonCellRelative_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (a z : Equiv.Perm (Fin n)) (q : RichardsonCellIndex a z → A) :
    (richardsonCellRelative a z q).map f = richardsonCellRelative a z (f ∘ q) := by
  unfold richardsonCellRelative
  rw [Matrix.map_mul,
    Matrix.map_nonsing_inv_of_isUnit_det _ _ (richardsonCellFirst_det_isUnit a z q),
    richardsonCellFirst_map, richardsonCellSecond_map]

/-- The coordinate algebra of the open Richardson intersection, as the scheme
equalizer of the normalized ordinary and opposite affine cell flags. -/
def richardsonCellIdeal (k : Type*) [CommRing k] (a z : Equiv.Perm (Fin n)) :
    Ideal (MvPolynomial (RichardsonCellIndex a z) k) :=
  Ideal.span (Set.range fun p : {ij : Fin n × Fin n // ij.2 < ij.1} =>
    richardsonCellRelative a z (MvPolynomial.X (R := k)) p.val.1 p.val.2)

/-- The affine open Richardson stratum in its two cell coordinates. -/
abbrev RichardsonCellRing (k : Type*) [CommRing k] (a z : Equiv.Perm (Fin n)) :=
  MvPolynomial (RichardsonCellIndex a z) k ⧸ richardsonCellIdeal k a z

/-- The scheme of pairs of affine cell flags agreeing in the full flag scheme. -/
def richardsonCellScheme (k : Type*) [CommRing k] (a z : Equiv.Perm (Fin n)) : Scheme :=
  Spec (.of (RichardsonCellRing k a z))

/-- The coordinate ring of the open Richardson stratum is of finite type. -/
instance richardsonCellRing_finiteType (k : Type*) [CommRing k] (a z : Equiv.Perm (Fin n)) :
    Algebra.FiniteType k (RichardsonCellRing k a z) := inferInstance

/-- The universal two lists of inversion coordinates. -/
def richardsonCellCoordinate (k : Type*) [CommRing k] (a z : Equiv.Perm (Fin n))
    (i : RichardsonCellIndex a z) : RichardsonCellRing k a z :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Evaluating the universal relative matrix of the Richardson cell at `q` gives the relative matrix
at `q`. -/
theorem aeval_richardsonCellRelative (a z : Equiv.Perm (Fin n))
    (q : RichardsonCellIndex a z → A) :
    (richardsonCellRelative a z (MvPolynomial.X (R := k))).map (aeval q).toRingHom =
      richardsonCellRelative a z q := by
  rw [richardsonCellRelative_map]
  congr 1
  exact funext (aeval_X q)

/-- Algebra points of the two-cell equalizer over every coefficient algebra. -/
def richardsonCellAlgebraPoints (a z : Equiv.Perm (Fin n)) :
    (RichardsonCellRing k a z →ₐ[k] A) ≃
      {q : RichardsonCellIndex a z → A // (richardsonCellRelative a z q).IsUpperTriangular} := by
  let I := richardsonCellIdeal k a z
  let J := Ideal.Quotient.mkₐ k I
  let coord (f : RichardsonCellRing k a z →ₐ[k] A) (i : RichardsonCellIndex a z) :=
    f (richardsonCellCoordinate k a z i)
  have hCoord (f : RichardsonCellRing k a z →ₐ[k] A) : aeval (coord f) = f.comp J := by
    ext i
    rw [aeval_X]
    rfl
  let lift
      (q : {q : RichardsonCellIndex a z → A // (richardsonCellRelative a z q).IsUpperTriangular}) :
      RichardsonCellRing k a z →ₐ[k] A :=
    Ideal.Quotient.liftₐ I (aeval q.val) (by
      have hI : I ≤ RingHom.ker (aeval (R := k) q.val).toRingHom := by
        change richardsonCellIdeal k a z ≤ _
        unfold richardsonCellIdeal
        rw [Ideal.span_le]
        rintro _ ⟨e, rfl⟩
        change ((richardsonCellRelative a z (MvPolynomial.X (R := k))).map
          (aeval q.val).toRingHom) e.val.1 e.val.2 = 0
        rw [aeval_richardsonCellRelative]
        exact q.property e.property
      exact fun _ h => hI h)
  refine
    { toFun := fun f => ⟨coord f, fun i j hij => ?_⟩
      invFun := lift
      left_inv := fun f => ?_
      right_inv := fun q => ?_ }
  · rw [← aeval_richardsonCellRelative (k := k) a z (coord f)]
    change aeval (coord f) (richardsonCellRelative a z (MvPolynomial.X (R := k)) i j) = 0
    rw [hCoord]
    change f (Ideal.Quotient.mk I (richardsonCellRelative a z (MvPolynomial.X (R := k)) i j)) = 0
    have he : richardsonCellRelative a z (MvPolynomial.X (R := k)) i j ∈ I := by
      apply Ideal.subset_span
      exact Set.mem_range_self (⟨(i, j), hij⟩ : {ij : Fin n × Fin n // ij.2 < ij.1})
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr he, map_zero]
  · apply AlgHom.ext
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I b
    change aeval (coord f) p = (f.comp J) p
    rw [hCoord]
  · apply Subtype.ext
    funext i
    change aeval q.val (MvPolynomial.X i) = q.val i
    exact aeval_X q.val i

/-- The coordinates of the point attached to an algebra homomorphism are its values on the universal
coordinates. -/
theorem richardsonCellAlgebraPoints_coordinate (a z : Equiv.Perm (Fin n))
    (f : RichardsonCellRing k a z →ₐ[k] A) (i : RichardsonCellIndex a z) :
    (richardsonCellAlgebraPoints a z f).val i = f (richardsonCellCoordinate k a z i) :=
  rfl

end

end Counting
