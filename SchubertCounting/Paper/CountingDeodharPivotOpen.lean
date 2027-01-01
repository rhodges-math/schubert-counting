module

public import SchubertCounting.Paper.CountingDeodharRichardsonFrames
public import SchubertCounting.FlagVarieties.Charts.BigCellFunction
public import Mathlib.RingTheory.Localization.Away.Basic

/-! # The opposite pivot open inside the first affine Schubert cell -/

@[expose] public section

namespace Counting

open FlagVarieties Matrix MvPolynomial SchubertIntersections
open scoped Matrix

noncomputable section

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "Rev" => (Fin.revPerm : Equiv.Perm (Fin n))

/-- The product of pivot block determinants on the first affine cell. -/
def richardsonPivotPolynomial (k : Type*) [CommRing k] (a z : Equiv.Perm (Fin n)) :
    MvPolynomial (CellIndex a) k :=
  ∏ i : Fin (n + 1), (bigCellBlock z i.val (cellMatrix a MvPolynomial.X)).det

/-- The first affine cell with the opposite pivot inverted. -/
abbrev RichardsonPivotRing (k : Type*) [CommRing k] (a z : Equiv.Perm (Fin n)) :=
  Localization.Away (richardsonPivotPolynomial k a z)

/-- The first cell coordinates on the opposite pivot open. -/
def richardsonPivotCoordinate (k : Type*) [CommRing k] (a z : Equiv.Perm (Fin n))
    (i : CellIndex a) :
    RichardsonPivotRing k a z :=
  algebraMap _ _ (MvPolynomial.X i : MvPolynomial (CellIndex a) k)

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The pivot polynomial evaluates to the product of the leading block determinants. -/
theorem aeval_richardsonPivotPolynomial (a z : Equiv.Perm (Fin n)) (x : CellIndex a → A) :
    aeval x (richardsonPivotPolynomial k a z) =
      ∏ i : Fin (n + 1), (bigCellBlock z i.val (cellMatrix a x)).det := by
  let f : MvPolynomial (CellIndex a) k →+* A := (aeval x).toRingHom
  have hF : (cellMatrix a (MvPolynomial.X (R := k))).map f = cellMatrix a x := by
    rw [map_cellMatrix]
    exact congrArg (cellMatrix a) (funext (aeval_X x))
  rw [richardsonPivotPolynomial, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change f (bigCellBlock z i.val (cellMatrix a MvPolynomial.X)).det = _
  rw [RingHom.map_det]
  change ((bigCellBlock z i.val (cellMatrix a MvPolynomial.X)).map f).det = _
  rw [bigCellBlock_map, hF]

/-- Inverting the pivot polynomial is exactly membership in the opposite big
cell, including on arbitrary coefficient algebras. -/
theorem isUnit_aeval_richardsonPivotPoly_iff (a z : Equiv.Perm (Fin n))
    (x : CellIndex a → A) :
    IsUnit (aeval x (richardsonPivotPolynomial k a z)) ↔ InBigCell z (cellFlag a x) := by
  rw [aeval_richardsonPivotPolynomial, IsUnit.prod_univ_iff]
  exact (inBigCell_matrixFlag_iff z _ (cellMatrix_isUnit_det a x)).symm

/-- The universal first-cell point over the pivot localization lies in the
opposite big cell. -/
theorem richardsonPivotCoordinate_inBigCell (k : Type*) [CommRing k] (a z : Equiv.Perm (Fin n)) :
    InBigCell z (cellFlag a (richardsonPivotCoordinate k a z)) := by
  apply (isUnit_aeval_richardsonPivotPoly_iff (k := k) a z _).mp
  have hEval : aeval (richardsonPivotCoordinate k a z) =
      IsScalarTower.toAlgHom k (MvPolynomial (CellIndex a) k) (RichardsonPivotRing k a z) := by
    ext i
    rw [aeval_X]
    rfl
  rw [hEval]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- The universal coordinate tuple satisfies the Richardson equations. -/
theorem richardsonCellCoordinate_upper (k : Type*) [CommRing k] (a z : Equiv.Perm (Fin n)) :
    (richardsonCellRelative a z (richardsonCellCoordinate k a z)).IsUpperTriangular := by
  let e := richardsonCellAlgebraPoints (k := k) (A := RichardsonCellRing k a z) a z
    (AlgHom.id k (RichardsonCellRing k a z))
  have he : e.val = richardsonCellCoordinate k a z :=
    funext (richardsonCellAlgebraPoints_coordinate a z (AlgHom.id k (RichardsonCellRing k a z)))
  exact he ▸ e.property

/-- A Richardson point necessarily lies in the opposite pivot big cell. -/
theorem richardsonCellFirst_inBigCell (a z : Equiv.Perm (Fin n))
    (q : RichardsonCellIndex a z → A) (hq : (richardsonCellRelative a z q).IsUpperTriangular) :
    InBigCell z (cellFlag a (q ∘ Sum.inl)) := by
  have hFlag := (richardsonCellRelative_iff_flags a z q).mp hq
  change InBigCell z (matrixFlag (richardsonCellFirst a z q) _)
  rw [hFlag]
  exact (matrixFlag_congr' (richardsonCellSecond_eq_perm_mul a z q) (hg' :=
      isUnit_det_perm_mul z (cellLower_isLowerUnitriangular (Rev * z) (q ∘ Sum.inr)))).symm ▸
    inBigCell_matrixFlag_perm_mul z (cellLower_isLowerUnitriangular (Rev * z) (q ∘ Sum.inr))

/-- The pivot polynomial, evaluated at the first-list coordinates of the Richardson cell, is a
unit. -/
theorem richardsonCell_pivot_unit (k : Type*) [CommRing k] (a z : Equiv.Perm (Fin n)) :
    IsUnit (aeval (richardsonCellCoordinate k a z ∘ Sum.inl) (richardsonPivotPolynomial k a z)) :=
  (isUnit_aeval_richardsonPivotPoly_iff (k := k) a z _).mpr
    (richardsonCellFirst_inBigCell a z _ (richardsonCellCoordinate_upper k a z))

/-- Restriction of functions from the opposite pivot open of the first cell to
the Richardson stratum. -/
def richardsonPivotToCell (k : Type*) [CommRing k] (a z : Equiv.Perm (Fin n)) :
    RichardsonPivotRing k a z →ₐ[k] RichardsonCellRing k a z :=
  IsLocalization.Away.liftAlgHom (f := aeval (richardsonCellCoordinate k a z ∘ Sum.inl))
    (richardsonPivotPolynomial k a z) (richardsonCell_pivot_unit k a z)

/-- The map to the Richardson coordinate ring sends each pivot coordinate to the corresponding
first-list coordinate. -/
theorem richardsonPivotToCell_coordinate (k : Type*) [CommRing k] (a z : Equiv.Perm (Fin n))
    (i : CellIndex a) :
    richardsonPivotToCell k a z (richardsonPivotCoordinate k a z i) =
      richardsonCellCoordinate k a z (.inl i) := by
  have h := IsLocalization.Away.lift_eq (S := RichardsonPivotRing k a z)
    (g := (aeval (richardsonCellCoordinate k a z ∘ Sum.inl)).toRingHom)
    (richardsonPivotPolynomial k a z) (richardsonCell_pivot_unit k a z) (MvPolynomial.X i)
  exact h.trans (aeval_X (richardsonCellCoordinate k a z ∘ Sum.inl) i)

end

end Counting
