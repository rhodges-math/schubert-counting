module

public import SchubertCounting.Paper.CountingSchubertTransverseDual
public import SchubertCounting.SchubertIntersections.CellDecomposition
public import SchubertCounting.FlagVarieties.Charts.BigCellBaseChange
public import Mathlib.AlgebraicGeometry.Stalk

/-! # Flag charts and their specialization over the dual numbers -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory FlagVarieties SchubertIntersections
open FlagVarieties.Foundations.QuotientCharts

universe u

variable {K : Type u} [Field K] {n : ℕ}
local notation "D" => DualNumber K
local notation "Mat" => Matrix (Fin n) (Fin n)

/-- The dual numbers over a field form a local ring. -/
instance dualNumber_isLocalRing : IsLocalRing D := by
  apply IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add
  intro a b h
  have h' : IsUnit (a.fst + b.fst) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mp h
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add h').imp
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr

/-- The first projection of the dual numbers is a local homomorphism. -/
instance dualNumber_fst_isLocalHom : IsLocalHom (TrivSqZeroExt.fstHom K K K).toRingHom :=
  ⟨fun _ h => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h⟩

/-- The ground field is an algebra over the dual numbers through the first projection. -/
local instance dualNumberFstAlgebra : Algebra D K :=
  (TrivSqZeroExt.fstHom K K K).toRingHom.toAlgebra

local instance : IsScalarTower K D K := IsScalarTower.of_algHom (TrivSqZeroExt.fstHom K K K)

/-- The reduction of a flag over the dual numbers to its ground-field point. -/
noncomputable def dualFlagReduction (P : CoordinateFlag D n) : CoordinateFlag K n :=
  coordinateRingFlagBaseChange (B := K) P

/-- The classifying map of the reduced dual flag is the restriction to the ground field. -/
theorem dualFlagReduction_point (P : CoordinateFlag D n) :
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫
      FlagScheme.ofRingFlag K P = FlagScheme.ofRingFlag K (dualFlagReduction P) :=
  FlagScheme.ofRingFlag_baseChange P

/-- An affine flag chart containing the reduction contains the full dual-number point. -/
theorem dual_flag_inBigCell_of_reduction (w : Equiv.Perm (Fin n)) (P : CoordinateFlag D n)
    (h : InBigCell w (dualFlagReduction P)) : InBigCell w P := by
  let f := FlagScheme.ofRingFlag K P
  let g := bigCellChart K w
  have hs : FlagScheme.ofRingFlag K (dualFlagReduction P) (IsLocalRing.closedPoint K) ∈
      Set.range g := by
    rw [← spec_bigCellPoint_bigCellChart (R := K) h]
    exact ⟨_, rfl⟩
  have he := congrArg (fun z : Spec (.of K) ⟶ FlagScheme K n => z (IsLocalRing.closedPoint K))
    (dualFlagReduction_point P)
  change f (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)
    (IsLocalRing.closedPoint K)) = _ at he
  let _ : IsLocalHom (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom).hom :=
    dualNumber_fst_isLocalHom
  rw [Spec_closedPoint] at he
  have hc : f (IsLocalRing.closedPoint D) ∈ bigCell K w := by
    change f (IsLocalRing.closedPoint D) ∈ Set.range g
    exact he.symm ▸ hs
  have htop : f ⁻¹ᵁ (bigCell K w) = ⊤ :=
    Scheme.preimage_eq_top_of_closedPoint_mem f hc
  have hrange : Set.range f ⊆ Set.range g := by
    rintro _ ⟨p, rfl⟩
    change p ∈ f ⁻¹ᵁ (bigCell K w)
    rw [htop]
    trivial
  exact inBigCell_of_factors w P (IsOpenImmersion.lift g f hrange)
    (IsOpenImmersion.lift_fac g f hrange)

/-- Every flag over the dual numbers is the first-order motion of a scalar frame. -/
theorem exists_dual_frame (P : CoordinateFlag D n) :
    ∃ (G A : Mat K) (hG : IsUnit G.det),
      matrixFlag (dualFrame G (A * G)) (dualFrame_isUnit_det G (A * G) hG) = P := by
  obtain ⟨w, hw⟩ := exists_inBigCell (dualFlagReduction P)
  let h := dual_flag_inBigCell_of_reduction w P hw
  let M := bigCellMatrix h
  let G := fstBlk M
  have hG : IsUnit G.det := isUnit_det_map (TrivSqZeroExt.fstHom K K K).toRingHom
    (isUnit_det_bigCellMatrix h)
  let A := epsBlk M * G⁻¹
  have he : dualFrame G (A * G) = M := by
    have hp : A * G = epsBlk M :=
      Matrix.nonsing_inv_mul_cancel_right G (epsBlk M) hG
    rw [hp]
    exact dualFrame_fstBlk_epsBlk M
  exact ⟨G, A, hG, (matrixFlag_congr' he).trans (matrixFlag_bigCellMatrix h)⟩

end Counting
