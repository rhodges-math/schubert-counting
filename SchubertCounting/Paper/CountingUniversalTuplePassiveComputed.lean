module

public import SchubertCounting.Paper.CountingUniversalTupleComputed
public import SchubertCounting.Paper.CountingUniversalTuplePassiveGeneric

/-! # A passive generic model at any multiple of the computed size -/

@[expose] public section

namespace Counting.FoldedTupleShape

open Matrix SkewFields FPFields

variable (R : FoldedTupleShape) (z : List Bool)

/-- A fresh bound on the passive pencil size gives a generic cyclic tuple at every
positive multiple of the corresponding folded size. -/
theorem exists_cyclicPassiveGeneric (hv : R.base.Valid z) (hs : 0 < R.sizeBound z)
    (u : ℕ) (hu : 0 < u) :
    ∃ m : ℕ, m + 1 = R.tupleSize z * u ∧
      let k := R.base.code.K z
      let L := Laur (RationalVarField k (Fin (m + 1)))
      let W := FoldedPassiveVar (R.active z) (m + 1)
      FixedJoin.PreservesFullness
        ((algebraMap L (RationalVarField L W)).comp (rationalSplitConst k m))
        (optLetter (fun i => foldedPassiveSplit (l := R.active z) (rationalCyclicSplit k m)
          (foldedCyclicPassiveGeneric k m (R.active z) i))) (R.sizeBound z) := by
  obtain ⟨h, Y, he, _, hY⟩ := R.tupleCode_ordinary_fullness z hv hs
  have hpos : 0 < R.tupleSize z := by
    unfold tupleSize totalDegree cycle orbit foldedCycle foldedOrbitCount
    exact Nat.mul_pos (by positivity)
      (Nat.mul_pos (by positivity) (foldedBinaryWorkingDegree_pos _ _ _))
  have hRepeated :
      ∃ (t : ℕ) (Z : Fin (R.active z) → Matrix (Fin t) (Fin t) (R.base.code.K z)),
        0 < t ∧ t = R.tupleSize z * u ∧
          FixedJoin.PreservesFullness (RingHom.id (R.base.code.K z)) (optLetter Z)
            (R.sizeBound z) :=
    ⟨h * u, fun i => tensorRepeat u (Y i), Nat.mul_pos (he.symm ▸ hpos) hu,
      congrArg (fun v => v * u) he, foldedPassive_repeat_preservesFullness Y hY u⟩
  obtain ⟨t, Z, ht, hsize, hZ⟩ := hRepeated
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  exact ⟨m, hsize, foldedCyclicPassive_preservesFullness Z hZ⟩

end Counting.FoldedTupleShape
