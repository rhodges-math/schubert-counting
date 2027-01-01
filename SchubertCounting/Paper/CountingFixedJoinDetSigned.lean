module

public import SchubertCounting.Paper.CountingFixedJoinDetModel
public import SchubertCounting.Paper.CountingFixedJoinProductScalarCorrect

/-! # Exact signed determinant order at the fixed product tuple -/

@[expose] public section

namespace Counting.FixedJoin.ProductScalarModel

open Matrix SkewFields

variable {E D K : Type} [Field E] [DecidableEq E] [Finite E]
  [DivisionRing D] [Field K] [Algebra E D] {g r s hX hY h : ℕ}

/-- The computed order of the weighted square is its intrinsic determinant order,
including the infinite order of a singular pencil. -/
theorem detOrder_correct (M : ProductScalarModel E D K (Fin g) (Fin r) s hX hY h)
    (hRational : PreservesFullness (RingHom.id (FreeExtension E (Fin r)))
      (fun l => (optLetter M.TX l).map FreeExtension.coeffIncl) (s + 1))
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) E)
    (width : ℕ) (costX : Fin g → ℤ) (costY : Fin r → ℤ)
    (hCostX : ∀ i, |costX i| < (2 : ℤ) ^ width) (hCostY : ∀ j, |costY j| < (2 : ℤ) ^ width) :
    productDetOrder C M.TX M.TY M.eX M.eY width costX costY =
      some (Counting.detOrder (twoGroupCostedPencil C (Sum.elim costX costY))) := by
  apply M.detOrder_correct_of_scalarQuery hRational C width costX costY
  intro j hj hjs B u v J hJ hBase
  simpa only [List.map_singleton, ProductScalarModel.restrict] using
    (M.restrict hj hjs).scalarOrders_correct B width costX costY hCostX hCostY v [u] hBase J hJ

end Counting.FixedJoin.ProductScalarModel
