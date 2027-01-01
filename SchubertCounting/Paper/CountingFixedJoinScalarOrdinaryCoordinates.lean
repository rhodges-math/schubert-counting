module

public import SchubertCounting.Paper.CountingFixedJoinScalarGenericCoordinates
public import SchubertCounting.Paper.CountingUniversalTupleCyclicFractionFullness

/-! # The generic coefficient embedding at the cyclic passive tuple -/

@[expose] public section

namespace Counting.FixedJoin

open CentralMultivar FPFields GaussSeries Matrix SkewFields

noncomputable section

variable (k : Type) [Field k] (g r a m : ℕ)

local notation "b" => m + 1
local notation "F₀" => Laur (RationalVarField k (Fin b))
local notation "F" => RationalVarField F₀ (FoldedPassiveVar r b)
local notation "K" => RationalVarField F (FoldedPassiveVar g a)
local notation "T" => TensorGenField k (Fin g) (Fin r) a b

/-- The coefficient field embedding identifies generic ordinary coordinates
with the split passive matrices and independent central active matrices. -/
def scalarCyclicOrdinaryMap : T →+* K :=
  scalarNestedCoordinates (rationalSplitConst k m) (rationalCyclic_splitBasis_isUnit k m).unit

/-- The embedding sends constants to the split constants. -/
theorem scalarCyclicOrdinaryMap_const (x : k) :
    scalarCyclicOrdinaryMap k g r a m (algebraMap k T x) =
      algebraMap F K (foldedCyclicFractionSplitConst (ι := FoldedPassiveVar r b) k m x) :=
  scalarNestedCoordinates_const (rationalSplitConst k m) _ x

/-- The embedding sends the generic first-list matrices to the generic matrices. -/
theorem scalarCyclicOrdinaryMap_first (i : Fin g) :
    (tensorGenericFirst k g r a b i).map (scalarCyclicOrdinaryMap k g r a m) =
      genMatrix F g a i :=
  Matrix.ext fun p q => scalarNestedCoordinates_first (rationalSplitConst k m) _ i p q

/-- The embedding sends the generic second-list matrices to the split passive matrices. -/
theorem scalarCyclicOrdinaryMap_second (j : Fin r) :
    (tensorGenericSecond k g r a b j).map (scalarCyclicOrdinaryMap k g r a m) =
      (foldedPassiveSplit (rationalCyclicSplit k m) (foldedCyclicPassiveGeneric k m r j)).map
        (algebraMap F K) := by
  refine Matrix.ext fun p q => ?_
  rw [Matrix.map_apply, scalarCyclicOrdinaryMap, scalarNestedCoordinates_second, Matrix.map_apply]
  unfold foldedCyclicPassiveGeneric
  rw [foldedPassiveGeneric_split]
  congr 1

end

end Counting.FixedJoin
