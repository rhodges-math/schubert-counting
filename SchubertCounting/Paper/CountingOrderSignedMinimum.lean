module

public import SchubertCounting.Paper.CountingLetterRankMinimum
public import SchubertCounting.Paper.CountingOrderPriceLaurCoeff
public import SchubertCounting.Paper.CountingOrderDigitRunSpec

/-! # The minimum ordinary determinant order at signed costs -/

@[expose] public section

namespace Counting

open Matrix SkewFields

/-- At signed letter costs, the skew determinant order is the minimum normalized
ordinary determinant order over finite extensions and positive tensor sizes. -/
theorem twoGroupCosted_order_isLeast {k : Type} [Field k] [Finite k] {n g h : ℕ}
    (C : Option (Fin g ⊕ Fin h) → Matrix (Fin n) (Fin n) k) (a : Fin g ⊕ Fin h → ℤ) :
    IsLeast (twoGroupSubstitutionOrders (OrderPrice.valuedCoefficients C a))
      (WithTop.map (fun j : ℤ => (j : ℚ)) (detOrder (twoGroupCostedPencil C a))) := by
  rw [← OrderPrice.twoGroupPencilLaur_valued C a]
  exact twoGroup_order_isLeast (OrderPrice.valuedCoefficients C a)

namespace OrderDigitPort

end OrderDigitPort

end Counting
