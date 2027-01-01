module

public import SchubertCounting.Paper.CountingFixedJoinDigitLoopCode

/-! # Exact flag reads at the sign and ordinary digits of a packed cost -/

@[expose] public section

namespace Counting.FixedJoin

open LinearProgramming

/-- The first flag is the constant coefficient and the later flags are
the mathematical signed digits of the two's-complement costs. -/
theorem joinDigitFlagsS_read {W t l : ℕ} (cost : ℕ → ℤ)
    (hf : ∀ (i : Fin l), Fits (W + 1) (cost i.val))
    (sign : Bool) (ht : sign = false → t < W) (k : Fin (l + 1)) :
    (joinDigitFlagsS (vecStr (W + 1) cost l) (W + 1) t l sign)[k.val]?.getD false =
      (finSuccEquiv l k).elim sign
        (fun i => if sign then decide (0 ≤ cost i.val) else signedOrderBit W t (cost i.val)) := by
  rw [joinDigitFlagsS, List.getElem?_map, List.getElem?_range k.isLt]
  simp only [Option.map_some, Option.getD_some]
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [Fin.val_zero, finSuccEquiv_zero, Option.elim_none, orderCostBitS_zero]
  · simp only [finSuccEquiv_succ, Option.elim_some, Fin.val_succ]
    cases sign
    · exact orderCostBitS_succ cost j.isLt (hf j) (ht rfl) false
    · simp only [orderCostBitS, Nat.succ_ne_zero, Nat.add_sub_cancel, ite_false, ite_true]
      rw [blockOf_vecStr j.isLt, msb_word (hf j)]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_lt]

end Counting.FixedJoin
