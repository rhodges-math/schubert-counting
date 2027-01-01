module

public import SchubertCounting.Paper.CountingFixedJoinProductXSection
public import SchubertCounting.Paper.CountingOrderPriceTensor
public import SchubertCounting.Paper.CountingLetterRankMinimum

/-! # Exchanging the two groups in the ordinary determinant minimum -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E : Type} [Field E] {s g r a b : ℕ}

/-- Exchanging the groups and their tensor factors preserves the ordinary determinant order. -/
theorem detOrder_twoGroupTensorLaur_swap
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) (Laur E))
    (X : Fin g → Matrix (Fin a) (Fin a) E) (Y : Fin r → Matrix (Fin b) (Fin b) E) :
    detOrder (twoGroupTensorLaur (swapProductCoeffs C) Y X) =
      detOrder (twoGroupTensorLaur C X Y) := by
  rw [OrderPrice.twoGroupTensor_eq_comp, detOrder_submatrix_equiv,
    OrderPrice.twoGroupTensor_eq_comp, detOrder_submatrix_equiv]
  let e := (Equiv.refl (Fin s)).prodCongr (Equiv.prodComm (Fin a) (Fin b))
  let A := Matrix.comp _ _ _ _ _ (Incidence.evalOverRing (scalar (Fin b × Fin a)) C
    (OrderPrice.tensorLetters X Y))
  let B := Matrix.comp _ _ _ _ _ (Incidence.evalOverRing (scalar (Fin a × Fin b))
    (swapProductCoeffs C) (OrderPrice.tensorLetters Y X))
  let σ := Equiv.sumComm (Fin r) (Fin g)
  have h : A.submatrix e e = B := by
    refine Matrix.ext ?_
    rintro ⟨i, u, v⟩ ⟨j, p, q⟩
    change Incidence.evalOverRing _ C (OrderPrice.tensorLetters X Y) i j (v, u) (q, p) =
      Incidence.evalOverRing _ (swapProductCoeffs C) (OrderPrice.tensorLetters Y X) i
          j (u, v) (p, q)
    have heq : (v, u) = (q, p) ↔ (u, v) = (p, q) := by
      simp only [Prod.mk.injEq, and_comm]
    simp only [Incidence.evalOverRing, Matrix.add_apply, Matrix.sum_apply, Matrix.scalar_apply,
      Matrix.diagonal_mul, Matrix.diagonal_apply, heq]
    change (if (u, v) = (p, q) then C none i j else 0) +
        (∑ l : Fin g ⊕ Fin r, C (some l) i j * OrderPrice.tensorLetters X Y l (v, u) (q, p)) =
      (if (u, v) = (p, q) then C none i j else 0) +
        (∑ l : Fin r ⊕ Fin g, C (some (σ l)) i j * OrderPrice.tensorLetters Y X l (u, v) (p, q))
    congr 1
    rw [← σ.bijective.sum_comp]
    refine Finset.sum_congr rfl fun l _ => congrArg (C (some (σ l)) i j * ·) ?_
    cases l <;> change MNSeries.C _ * MNSeries.C _ = MNSeries.C _ * MNSeries.C _ <;>
      rw [← map_mul, ← map_mul, mul_comm]
  exact (congrArg detOrder h).symm.trans (detOrder_submatrix_equiv A e)

private theorem twoGroupSubstitutionOrders_swap_subset
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) (Laur E)) :
    twoGroupSubstitutionOrders (swapProductCoeffs C) ⊆ twoGroupSubstitutionOrders C := by
  rintro x ⟨K, _, _, _, a, b, X, Y, ha, hb, hx⟩
  refine ⟨K, inferInstance, inferInstance, inferInstance, b, a, Y, X, hb, ha, ?_⟩
  have hm : (fun l => ((swapProductCoeffs C) l).map (mapL (algebraMap E K))) =
      swapProductCoeffs (fun l => (C l).map (mapL (algebraMap E K))) := rfl
  rw [hx, hm, ← detOrder_eq_ordL_detL, detOrder_twoGroupTensorLaur_swap,
    detOrder_eq_ordL_detL, Nat.mul_comm a b]

/-- Exchanging the groups preserves the entire set of normalized substitution orders. -/
theorem twoGroupSubstitutionOrders_swap
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) (Laur E)) :
    twoGroupSubstitutionOrders (swapProductCoeffs C) = twoGroupSubstitutionOrders C := by
  refine le_antisymm (twoGroupSubstitutionOrders_swap_subset C) ?_
  have he : swapProductCoeffs (swapProductCoeffs C) = C := by
    funext l
    rcases l with _ | (i | i) <;> rfl
  simpa only [he] using twoGroupSubstitutionOrders_swap_subset (swapProductCoeffs C)

/-- The intrinsic generic Laurent determinant order is independent of which group
is adjoined first. -/
theorem detOrder_twoGroupPencilLaur_swap [Finite E]
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) (Laur E)) :
    detOrder (twoGroupPencilLaur (swapProductCoeffs C)) = detOrder (twoGroupPencilLaur C) := by
  have h := twoGroup_order_isLeast (swapProductCoeffs C)
  rw [twoGroupSubstitutionOrders_swap] at h
  apply WithTop.map_injective (f := fun z : ℤ => (z : ℚ)) Int.cast_injective
  exact h.unique (twoGroup_order_isLeast C)

end Counting.FixedJoin
