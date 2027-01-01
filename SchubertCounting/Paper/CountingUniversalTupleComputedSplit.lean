module

public import SchubertCounting.Paper.CountingUniversalTupleComputed
public import SchubertCounting.Paper.CountingUniversalTupleCyclicFullness
public import SchubertCounting.Paper.CountingUniversalTupleReflect

/-! # The computed tuple for ordinary and cyclic coefficient models -/

@[expose] public section

namespace Counting

open Matrix Module SkewFields FPFields

noncomputable section

variable {k K L M : Type} [Field k] [Field K] [Field L] [Field M]
  [Algebra k K] [Algebra k M] [Algebra K L] [Algebra K M] [Algebra L M]
  [IsScalarTower k K M] [IsScalarTower K L M]
  [Fintype k] [Finite M] {l d s m : ℕ}

/-- The split certificate works for any positive size of the coded relative basis. -/
theorem FoldedSquareData.split_preservesFullness_cyclic_pos
    (T : FoldedSquareData (K := K) (L := L) (M := M) s (l + 1)) (hs : 1 ≤ s)
    (b : Basis (Fin d) k M) (hd : 0 < d) :
    FixedJoin.SplitPreservesFullness (rationalCyclicSplit k m)
      (optLetter (fun j => (regularSubMatrix b (T.affine j)).map (rationalSplitConst k m))) s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact T.split_preservesFullness_cyclic hs b

namespace FoldedTupleShape

variable (R : FoldedTupleShape) (z : List Bool)

/-- The same computed base-field tuple preserves fullness for ordinary coefficients and
for every split degree in the cyclic coefficient model. -/
theorem tupleCode_split_fullness (hv : R.base.Valid z) (hs : 0 < R.sizeBound z) :
    ∃ (h : ℕ) (Y : Fin (R.active z) → Matrix (Fin h) (Fin h) (R.base.code.K z)),
      0 < h ∧ h = R.tupleSize z ∧
      R.tupleCode z = FPNormRank.subCode R.base.code z (R.active z) h Y ∧
      FixedJoin.PreservesFullness (RingHom.id (R.base.code.K z)) (optLetter Y) (R.sizeBound z) ∧
      ∀ m, FixedJoin.SplitPreservesFullness (rationalCyclicSplit (R.base.code.K z) m)
        (optLetter (fun j => (Y j).map (rationalSplitConst (R.base.code.K z) m)))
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
  let Y (i : Fin (R.active z)) := regularSubMatrix w.basis (T.affine i)
  have hd : 0 < R.totalDegree z := by
    unfold totalDegree orbit foldedOrbitCount workingDegree
    exact Nat.mul_pos (by positivity) (foldedBinaryWorkingDegree_pos _ _ _)
  have hh : (T.m + 1) * R.totalDegree z = R.tupleSize z :=
    congrArg (fun n => n * R.totalDegree z) w.cycle_eq
  refine ⟨_, Y, Nat.mul_pos (Nat.succ_pos _) hd, hh, w.tuple_enc hs, ?_, ?_⟩
  · exact foldedPreservesFullness_of_map (constD k 0) (optLetter Y) <|
      T.regular_preservesFullness_basis hs w.basis
  · exact fun m => T.split_preservesFullness_cyclic_pos hs w.basis hd

end FoldedTupleShape
end
end Counting
