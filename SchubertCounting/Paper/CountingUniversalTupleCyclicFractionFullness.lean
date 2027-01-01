module

public import SchubertCounting.Paper.CountingUniversalTupleCyclicFractionAffine
public import SchubertCounting.Paper.CountingUniversalTupleSplitTransport
public import SchubertCounting.Paper.CountingUniversalTupleSplitBasis

/-! # The split fullness certificate with central rational variables -/

@[expose] public section

namespace Counting

open CentralMultivar GaussSeries Matrix Module SkewFields

attribute [local irreducible] cycS

noncomputable section

/-- The cyclic coefficient ring with adjoined central rational variables is a division ring. -/
local instance foldedCyclicFractionDivisionRing (k ι : Type*) [Field k] [Fintype ι]
    (m : ℕ) : DivisionRing (Frac (RationalCyclicDivision k m) ι) :=
  foldedFractionDivisionRing (RationalCyclicDivision k m) ι

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]

local notation "D[" k "," m "]" => Frac (RationalCyclicDivision k m) ι
local notation "F[" k "," m "]" => Laur (RationalVarField k (Fin (m + 1)))

private local instance splitLaurField (k : Type*) [Field k] (m : ℕ) : Field (F[k,m]) :=
  Laurent.instField (RationalVarField k (Fin (m + 1)))

private local instance splitVarField (k ι : Type*) [Field k] (m : ℕ) :
    Field (RationalVarField (F[k,m]) ι) :=
  inferInstanceAs (Field (FractionRing (MvPolynomial ι (F[k,m]))))


section Constants

variable {k : Type*} [Field k]

/-- The splitting representation for the cyclic coefficient ring with central variables. -/
def foldedCyclicFractionSplit (k : Type*) [Field k] (m : ℕ) :
    D[k,m] →+* Matrix (Fin (m + 1)) (Fin (m + 1)) (RationalVarField (F[k,m]) ι) :=
  splitCentralFraction (rationalCyclicSplit k m)

/-- The base field in the ordinary split field with central rational variables. -/
def foldedCyclicFractionSplitConst (k : Type*) [Field k] (m : ℕ) :
    k →+* RationalVarField (F[k,m]) ι :=
  (algebraMap (F[k,m]) (RationalVarField (F[k,m]) ι)).comp (rationalSplitConst k m)

/-- Change constants in the ordinary field of the split tensor. -/
def foldedCyclicFractionSplitMap {K : Type*} [Field K] (f : k →+* K) (m : ℕ) :
    RationalVarField (F[k,m]) ι →+* RationalVarField (F[K,m]) ι :=
  rationalVarMap (mapL (rationalVarMap f (Fin (m + 1)))) ι

/-- A constant splits as a scalar matrix. -/
theorem foldedCyclicFractionSplit_const (m : ℕ) (x : k) :
    foldedCyclicFractionSplit (ι := ι) k m
        (foldedFractionConst (ι := ι) (rationalCyclicConst k m x)) =
      Matrix.scalar (Fin (m + 1)) (foldedCyclicFractionSplitConst (ι := ι) k m x) := by
  unfold foldedCyclicFractionSplit
  rw [foldedFraction_split_const, rationalCyclicConst_split, Matrix.scalar_apply,
    Matrix.diagonal_map (map_zero _), Matrix.scalar_apply]
  rfl

/-- The splitting commutes with the maps induced by `f`. -/
theorem foldedCyclicFractionSplit_map {K : Type*} [Field K] (f : k →+* K) (m : ℕ)
    (x : D[k,m]) :
    foldedCyclicFractionSplit K m (foldedCyclicFractionMap f m x) =
      (foldedCyclicFractionSplit k m x).map (foldedCyclicFractionSplitMap f m) :=
  foldedFraction_split_map _ _ _ _ (rationalCyclicMap_split f m) x

omit [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] in
/-- The induced map of split coefficients sends constants to constants. -/
theorem foldedCyclicFractionSplitMap_const {K : Type*} [Field K] (f : k →+* K) (m : ℕ) (x : k) :
    foldedCyclicFractionSplitMap (ι := ι) f m (foldedCyclicFractionSplitConst k m x) =
      foldedCyclicFractionSplitConst K m (f x) := by
  simp only [foldedCyclicFractionSplitConst, foldedCyclicFractionSplitMap, RingHom.comp_apply,
    rationalVarMap_const, rationalSplitMap_const]

end Constants

variable {k K L M : Type} [Field k] [Field K] [Field L] [Field M]
  [Algebra k K] [Algebra k M] [Algebra K L] [Algebra K M] [Algebra L M]
  [IsScalarTower k K M] [IsScalarTower K L M]
  [Fintype k] [Finite M] {d l m s : ℕ}

/-- The same fixed tuple preserves fullness with the passive cyclic variables and any
additional central rational variables carried by the coefficient ring. -/
theorem FoldedSquareData.split_preservesFullness_cyclic_fraction
    (T : FoldedSquareData (K := K) (L := L) (M := M) s (l + 1)) (hs : 1 ≤ s)
    (b : Basis (Fin (d + 1)) k M) :
    FixedJoin.SplitPreservesFullness (foldedCyclicFractionSplit (ι := ι) k m)
      (optLetter (fun j => (regularSubMatrix b (T.affine j)).map
        (foldedCyclicFractionSplitConst k m))) s := by
  intro a ha C hC
  let _ := foldedCyclicFractionAlgebra (ι := ι) M m
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k M
  have hσ : orderOf σ = d + 1 := by
    rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, Module.finrank_eq_card_basis b,
      Fintype.card_fin]
  let f := foldedCyclicFractionMap (ι := ι) (algebraMap k K) m
  let e := foldedCyclicFractionMap (ι := ι) (algebraMap k M) m
  let C' := fun i => (C i).map f
  have hU := foldedNoShrink_magnus C' (foldedMap_magnus_full f C hC)
  have hh := T.affine_full_cyclic_fraction hs ha C' hU
  have hE : IsUnit (tensMat (fun i => (C i).map e) (optLetter T.affine)) := by
    change IsUnit (tensMat (fun i => (C i).map
      (foldedCyclicFractionMap (algebraMap k M) m)) (optLetter T.affine))
    rw [IsScalarTower.algebraMap_eq k K M, foldedCyclicFractionMap_comp]
    simpa only [C', f, Matrix.map_map, RingHom.coe_comp] using hh
  refine foldedRegular_split_full b σ hσ (foldedCyclicFractionSplitConst (ι := ι) k m)
    (foldedCyclicFractionSplitConst (ι := ι) M m)
    (foldedCyclicFractionSplitMap (ι := ι) (algebraMap k M) m)
    (foldedCyclicFractionSplitMap_const (algebraMap k M) m)
    (fun i => FixedJoin.splitCoeffs (foldedCyclicFractionSplit (ι := ι) k m) (C i)) T.affine
    (fun u => ?_)
  exact foldedSplit_twisted_full e (foldedCyclicFractionMap (σ ^ u.val).toRingHom m) (σ ^ u.val)
    (foldedCyclicFractionMap_fixes m _) (foldedCyclicFractionMap_const _ m)
    (foldedCyclicFractionSplit k m) (foldedCyclicFractionSplit M m)
    (foldedCyclicFractionSplitMap (algebraMap k M) m)
    (foldedCyclicFractionSplit_map _ m) (foldedCyclicFractionSplitConst M m)
    (foldedCyclicFractionSplit_const m) C T.affine hE

end
end Counting
