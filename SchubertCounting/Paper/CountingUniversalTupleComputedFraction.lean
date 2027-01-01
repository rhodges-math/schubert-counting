module

public import SchubertCounting.Paper.CountingUniversalTupleComputed
public import SchubertCounting.Paper.CountingUniversalTupleCyclicFractionFullness

/-! # One computed tuple for the intrinsic and cyclic-fraction models -/

@[expose] public section

namespace Counting

open CentralMultivar Matrix Module SkewFields FPFields

noncomputable section

attribute [local irreducible] cycS

/-- The cyclic coefficient ring with adjoined central rational variables is a division ring. -/
local instance computedCyclicFractionDivisionRing (k ι : Type*) [Field k] [Fintype ι]
    (m : ℕ) : DivisionRing (Frac (RationalCyclicDivision k m) ι) :=
  foldedFractionDivisionRing (RationalCyclicDivision k m) ι

private local instance splitLaurField (k : Type*) [Field k] (m : ℕ) :
    Field (Laur (RationalVarField k (Fin (m + 1)))) :=
  Laurent.instField (RationalVarField k (Fin (m + 1)))

private local instance splitVarField (k ι : Type*) [Field k] (m : ℕ) :
    Field (RationalVarField (Laur (RationalVarField k (Fin (m + 1)))) ι) :=
  inferInstanceAs (Field (FractionRing (MvPolynomial ι (Laur (RationalVarField k (Fin (m + 1)))))))

section Split

variable {ι k K L M : Type} [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  [Field k] [Field K] [Field L] [Field M]
  [Algebra k K] [Algebra k M] [Algebra K L] [Algebra K M] [Algebra L M]
  [IsScalarTower k K M] [IsScalarTower K L M] [Fintype k] [Finite M] {l d s m : ℕ}

/-- The cyclic-fraction certificate works for every positive degree of the coded basis. -/
theorem FoldedSquareData.split_preservesFullness_cyclicFrac_pos
    (T : FoldedSquareData (K := K) (L := L) (M := M) s (l + 1)) (hs : 1 ≤ s)
    (b : Basis (Fin d) k M) (hd : 0 < d) :
    FixedJoin.SplitPreservesFullness (foldedCyclicFractionSplit (ι := ι) k m)
      (optLetter (fun j => (regularSubMatrix b (T.affine j)).map
        (foldedCyclicFractionSplitConst k m))) s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact T.split_preservesFullness_cyclic_fraction hs b

end Split

namespace FoldedTupleShape

/-- The same coded tuple works over the intrinsic free coefficient field and the
passive cyclic division ring with independent central coordinates. -/
theorem tupleCode_split_fraction_fullness (R : FoldedTupleShape) (z : List Bool)
    (hv : R.base.Valid z) (hs : 0 < R.sizeBound z) :
    let k := R.base.code.K z
    ∃ (h : ℕ) (X : Fin (R.active z) → Matrix (Fin h) (Fin h) k),
      0 < h ∧ h = R.tupleSize z ∧
      R.tupleCode z = FPNormRank.subCode R.base.code z (R.active z) h X ∧
      (∀ r : ℕ, FixedJoin.PreservesFullness (RingHom.id (FreeExtension k (Fin r)))
        (fun l => (optLetter X l).map FreeExtension.coeffIncl) (R.sizeBound z)) ∧
      ∀ (m : ℕ) (ι : Type) [Fintype ι] [LinearOrder ι] [WellFoundedLT ι],
        FixedJoin.SplitPreservesFullness (foldedCyclicFractionSplit (ι := ι) k m)
          (optLetter (fun l => (X l).map (foldedCyclicFractionSplitConst k m)))
            (R.sizeBound z) := by
  obtain ⟨w⟩ := R.tupleData_exists z hv hs
  let k := R.base.code.K z
  let M := R.wrap.code.K z
  let _ := w.kK
  let _ := w.KL
  let _ := w.KM
  let _ := w.LM
  let _ := w.kM
  let _ := w.towerKLM
  let _ := w.towerkKM
  let _ : Fintype k := Fintype.ofEquiv _ (R.base.absoluteBasis hv).equivFun.toEquiv.symm
  let _ : Fintype M := Fintype.ofEquiv _ w.basis.equivFun.toEquiv.symm
  let _ : FiniteDimensional k M := Module.Finite.of_basis w.basis
  let T := w.square
  let X (i : Fin (R.active z)) := regularSubMatrix w.basis (T.affine i)
  have hd : 0 < R.totalDegree z := by
    unfold totalDegree orbit foldedOrbitCount workingDegree
    exact Nat.mul_pos (by positivity) (foldedBinaryWorkingDegree_pos _ _ _)
  have hh : (T.m + 1) * R.totalDegree z = R.tupleSize z :=
    congrArg (fun n => n * R.totalDegree z) w.cycle_eq
  refine ⟨_, X, Nat.mul_pos (Nat.succ_pos _) hd, hh, w.tuple_enc hs, ?_, ?_⟩
  · intro r
    exact T.regular_preservesFullness_basis (r := r) hs w.basis
  · intro m ι _ _ _
    exact T.split_preservesFullness_cyclicFrac_pos hs w.basis hd

end FoldedTupleShape

end

end Counting
