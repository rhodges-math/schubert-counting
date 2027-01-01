module

public import SchubertCounting.SchubertIntersections.SchubertRankMinors
public import SchubertCounting.SchubertIntersections.CellMinors
public import SchubertCounting.SchubertIntersections.CellDecomposition
public import SchubertCounting.SchubertIntersections.ForMathlib.ClosedPointImage

/-! # Bruhat containment of Schubert flag points in arbitrary characteristic -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties Schubert
open FlagVarieties.Foundations.QuotientCharts SchubertIntersections

universe u

variable {K : Type u} [Field K] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n)

private theorem orbitMap_matrix {A : Type u} [CommRing A] [Algebra K A]
    (G : Mat A) (hG : IsUnit G.det) :
    GLScheme.point K n (glPointOfMatrix K G hG) ≫ FlagScheme.orbitMap K n =
      FlagScheme.ofRingFlag K (matrixFlag G hG) := by
  rw [FlagScheme.orbitMap_point, matrixFlag]
  apply congrArg (FlagScheme.ofRingFlag K)
  congr 1
  apply LinearEquiv.toLinearMap_injective
  change Matrix.toLin' (GLScheme.pointMatrix K n (glPointOfMatrix K G hG)) = Matrix.toLin' G
  rw [pointMatrix_glPointOfMatrix]

/-- Pullback equations vanish on any ring-valued frame whose column flag factors
through the specified closed flag locus. -/
theorem conormal_glPoint_eval_eq_zero_of_factor {A : Type u} [CommRing A] [Algebra K A]
    (I : (FlagScheme K n).IdealSheafData) (G : Mat A) (hG : IsUnit G.det)
    (a : Spec (CommRingCat.of A) ⟶ I.subscheme)
    (ha : a ≫ I.subschemeι = FlagScheme.ofRingFlag K (matrixFlag G hG))
    {p : GLCoord K n} (hp : p ∈ preimageIdeal K n I) : glPointOfMatrix K G hG p = 0 := by
  let k := glPointOfMatrix K G hG
  let l := pullback.lift (GLScheme.point K n k) a ((orbitMap_matrix G hG).trans ha.symm)
  have hl : l ≫ pullback.fst (FlagScheme.orbitMap K n) I.subschemeι = GLScheme.point K n k :=
    pullback.lift_fst _ _ _
  have hpzero : (pullback.fst (FlagScheme.orbitMap K n) I.subschemeι).appTop
      (glCoordToGlobal K n p) = 0 := by
    rwa [preimageIdeal, Ideal.mem_comap, Scheme.IdealSheafData.comap, Scheme.Hom.ker_apply] at hp
  have hzero : (GLScheme.point K n k).appTop (glCoordToGlobal K n p) = 0 := by
    rw [← hl, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hpzero, map_zero]
  rw [point_appTop_glCoordToGlobal] at hzero
  exact (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.symm.injective
    (hzero.trans (map_zero _).symm)

variable [IsAlgClosed K]

private theorem eval_schubert_preimage (I : (FlagScheme K n).IdealSheafData) (G : Mat K)
    (hG : IsUnit G.det)
    (hI : FlagScheme.ofRingFlag K (matrixFlag G hG) (IsLocalRing.closedPoint K) ∈ I.support)
    {p : GLCoord K n} (hp : p ∈ preimageIdeal K n I) :
    glPointOfMatrix K G hG p = 0 := by
  let y := FlagScheme.ofRingFlag K (matrixFlag G hG)
  have hmem : y (IsLocalRing.closedPoint K) ∈ Set.range I.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hI
  have hy : y ≫ FlagScheme.toSpec K n = 𝟙 _ := by
    simp only [y, FlagScheme.ofRingFlag_toSpec, Algebra.algebraMap_self,
      CommRingCat.ofHom_id, Spec.map_id]
  obtain ⟨a, _, ha⟩ := exists_point_lift_of_mem_range
    (I.subschemeι ≫ FlagScheme.toSpec K n) (FlagScheme.toSpec K n) I.subschemeι rfl y hy hmem
  exact conormal_glPoint_eval_eq_zero_of_factor I G hG a ha hp

/-- A rational flag in a Schubert closure belongs to a Bruhat cell weakly below
the index of the closure. The rank minors use only determinant-one cell pivots. -/
theorem schubert_cell_bruhat_le_of_support (v w : Equiv.Perm (Fin n)) (x : CellIndex v → K)
    (h : FlagScheme.ofRingFlag K (cellFlag v x) (IsLocalRing.closedPoint K) ∈
      (schubertVariety K n w).support) : FinPermutation.StrongBruhatLE v w := by
  intro p q
  by_contra hle
  have ht : FinPermutation.bruhatRank w p q + 1 ≤ FinPermutation.bruhatRank v p q :=
    Nat.succ_le_of_lt (lt_of_not_ge hle)
  obtain ⟨I, J, hI, hJ, hdet⟩ := exists_cellMatrix_southwest_minor v x p q ht
  have hzero := eval_schubert_preimage (schubertVariety K n w) (cellMatrix v x)
    (cellMatrix_isUnit_det v x) h (schubertPreimageIdeal.coordinateMinor_mem K w hI hJ)
  rw [coordinateMinor_eval, hdet] at hzero
  exact one_ne_zero hzero

/-- Every rational point of a Schubert orbit closure has affine cell coordinates
whose permutation is weakly below that of the closure. -/
theorem exists_schubert_cell_of_support (w : Equiv.Perm (Fin n)) (P : CoordinateFlag K n)
    (h : FlagScheme.ofRingFlag K P (IsLocalRing.closedPoint K) ∈ (schubertVariety K n w).support) :
    ∃ (v : Equiv.Perm (Fin n)) (x : CellIndex v → K),
      FinPermutation.StrongBruhatLE v w ∧ cellFlag v x = P := by
  obtain ⟨v, x, rfl⟩ := exists_cellFlag_eq P
  exact ⟨v, x, schubert_cell_bruhat_le_of_support v w x h, rfl⟩

end Counting
