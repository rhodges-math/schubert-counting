module

public import SchubertCounting.Paper.CountingSpanAdjRows
public import SchubertCounting.Paper.CountingSpanSwapTensor

/-! # The tensor correction of adjacent row exchanges -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {n : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- Compute the tensor correction from the two cleared rows in processing order. -/
noncomputable def rowSwapDelta (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (A : Matrix (Fin n) (Fin n) K) (i : Fin (n - 1)) : V ⊗[ℚ] V :=
  let W := laterRowSpan A (letterRight i)
  let r := A.row (letterRight i)
  let s := A.row (letterLeft i)
  rowSwapTensor (ψ (rowPivotValue ν W r)) (ψ (rowPivotValue ν W s)) (ψ (rowPairDefect ν W r s))

/-- The correction is the tensor prescribed by the two old pivots and the new lower pivot. -/
theorem rowSwapDelta_eq (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (A : Matrix (Fin n) (Fin n) K) (i : Fin (n - 1)) :
    rowSwapDelta ν ψ A i =
      ψ (bottomPivotValue ν (permBlock (adjSwap i) * A) (letterRight i) -
        bottomPivotValue ν A (letterRight i)) ⊗ₜ[ℚ]
      ψ (bottomPivotValue ν (permBlock (adjSwap i) * A) (letterRight i) -
        bottomPivotValue ν A (letterLeft i)) := by
  have hv : bottomPivotValue ν (permBlock (adjSwap i) * A) (letterRight i) =
      rowPivotValue ν (laterRowSpan A (letterRight i)) (A.row (letterLeft i)) := by
    rw [bottomPivotValue, laterRowSpan_adjSwap A i (letterLeft_ne_letterRight i).symm,
      row_adjSwap_lower]
  rw [hv, bottomPivotValue, bottomPivotValue, laterRowSpan_letterLeft, rowSwapDelta]
  simp only [rowSwapTensor, rowPairDefect, map_sub, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub]
  abel

/-- Exchanging the same two rows twice adds a zero total correction. -/
theorem rowSwapDelta_adjSwap_add (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) (i : Fin (n - 1)) :
    rowSwapDelta ν ψ A i + rowSwapDelta ν ψ (permBlock (adjSwap i) * A) i = 0 := by
  have hR := row_not_mem_laterRowSpan hA (letterRight i)
  have hL := row_not_mem_laterRowSpan hA (letterLeft i)
  rw [laterRowSpan_letterLeft] at hL
  have hL' := mt Submodule.mem_sup_left hL
  have hRL := row_not_mem_sup_swap hR hL
  simp only [rowSwapDelta, laterRowSpan_adjSwap A i (letterLeft_ne_letterRight i).symm,
    row_adjSwap_lower, row_adjSwap_upper]
  rw [← rowPairDefect_comm ν hR hL' hL hRL]
  exact rowSwapTensor_add_reverse _ _ _

/-- The correction of a swap is independent of an exchange on a disjoint adjacent pair. -/
theorem rowSwapDelta_adjSwap_distant (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (A : Matrix (Fin n) (Fin n) K) (i j : Fin (n - 1))
    (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    rowSwapDelta ν ψ (permBlock (adjSwap j) * A) i = rowSwapDelta ν ψ A i := by
  have hLL : letterLeft i ≠ letterLeft j := by
    intro he
    have hv := congrArg Fin.val he
    simp only [letterLeft] at hv
    omega
  have hLR : letterLeft i ≠ letterRight j := by
    intro he
    have hv := congrArg Fin.val he
    simp only [letterLeft, letterRight] at hv
    omega
  have hRL : letterRight i ≠ letterLeft j := by
    intro he
    have hv := congrArg Fin.val he
    simp only [letterLeft, letterRight] at hv
    omega
  have hRR : letterRight i ≠ letterRight j := by
    intro he
    have hv := congrArg Fin.val he
    simp only [letterRight] at hv
    omega
  simp only [rowSwapDelta, laterRowSpan_adjSwap A j hRL, row_adjSwap_of_ne A j hRL hRR,
    row_adjSwap_of_ne A j hLL hLR]

end Counting
