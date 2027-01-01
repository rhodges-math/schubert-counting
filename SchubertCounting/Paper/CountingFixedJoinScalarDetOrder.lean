module

public import SchubertCounting.Paper.CountingFixedJoinDetSigned
public import SchubertCounting.Paper.CountingFixedJoinIntrinsicBound
public import Mathlib.Algebra.Order.AddGroupWithTop

/-! # Determinant interpretation of signed scalar replies -/

@[expose] public section

namespace Counting.FixedJoin.ProductScalarModel

open Matrix SkewFields

variable {E D K : Type} [Field E] [DivisionRing D] [Field K] [Algebra E D]
  {g r s hX hY h t : ℕ}
variable (M : ProductScalarModel E D K (Fin g) (Fin r) s hX hY h)

private theorem weightedBorder_square
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) E)
    (cost : Fin g ⊕ Fin r → ℤ) (u v : Fin s → E) :
    let e : Fin s ⊕ Unit ≃ Fin (s + 1) :=
      (Equiv.sumCongr (Equiv.refl (Fin s)) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
    let β : E →+* Laur (MNSeries (CostGroup (Fin g) 0) D) :=
      (mapL (MNSeries.C : D →+* MNSeries (CostGroup (Fin g) 0) D)).comp
        ((mapL (algebraMap E D)).comp MNSeries.C)
    (M.square (OrderPrice.valuedCoefficients (productOrderBorder C u v) cost)).submatrix e e =
      fromBlocks (M.square (OrderPrice.valuedCoefficients C cost))
        ((replicateCol Unit v).map β) ((replicateRow Unit u).map β) 0 := by
  dsimp only
  let f := Equiv.sumCongr (Equiv.refl (Fin s)) (Equiv.ofUnique Unit (Fin 1))
  let e : Fin s ⊕ Unit ≃ Fin (s + 1) := f.trans finSumFinEquiv
  have he (i : Fin s ⊕ Unit) : finSumFinEquiv.symm (e i) = f i :=
    Equiv.symm_apply_apply _ _
  change (M.square
      (OrderPrice.valuedCoefficients (productOrderBorder C u v) cost)).submatrix e e = _
  refine Matrix.ext fun i j => ?_
  cases i <;> cases j <;>
    simp [ProductScalarModel.square, letterPencilLaur, activeXCoeffs, evalDivisionPencil,
      OrderPrice.valuedCoefficients, productOrderBorder, he, f, piPow_zero]

/-- The weighted border has determinant order equal to the defining square's order
plus the order of the selected scalar. This includes a singular border. -/
theorem weightedBorder_detOrder
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) E)
    (cost : Fin g ⊕ Fin r → ℤ) (u v : Fin s → E)
    (J : (Matrix (Fin s) (Fin s) (Laur (MNSeries (CostGroup (Fin g) 0) D)))ˣ)
    (hJ : J.val = M.square (OrderPrice.valuedCoefficients C cost)) :
    detOrder (M.square (OrderPrice.valuedCoefficients (productOrderBorder C u v) cost)) =
      detOrder J.val + ordL (genericScalarOutput J
        (mapL (algebraMap E D) ∘ MNSeries.C ∘ u) (mapL (algebraMap E D) ∘ MNSeries.C ∘ v)) := by
  let uD := mapL (algebraMap E D) ∘ MNSeries.C ∘ u
  let vD := mapL (algebraMap E D) ∘ MNSeries.C ∘ v
  let inc := mapL (MNSeries.C : D →+* MNSeries (CostGroup (Fin g) 0) D)
  let U : Matrix Unit (Fin s) _ := (replicateRow Unit uD).map inc
  let V : Matrix (Fin s) Unit _ := (replicateCol Unit vD).map inc
  let e : Fin s ⊕ Unit ≃ Fin (s + 1) :=
    (Equiv.sumCongr (Equiv.refl (Fin s)) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
  let B := M.square (OrderPrice.valuedCoefficients (productOrderBorder C u v) cost)
  have hB : B.submatrix e e = fromBlocks J.val V U 0 := by
    rw [hJ]
    exact M.weightedBorder_square C cost u v
  obtain ⟨d, hd⟩ := exists_isOrdDet J.isUnit
  change detOrder B = detOrder J.val + ordL ((U * (J⁻¹).val * V) () ())
  rw [← detOrder_submatrix_equiv B e, hB, detOrder_inverse_border J hd,
    detOrder_unitIndex, detOrder_eq_finite hd]

variable [Finite E]

/-- The determinant order of an active square, up to and including the single-row
border, equals the normalized two-group determinant order. -/
theorem square_detOrder_eq_costed
    (hRational : PreservesFullness (RingHom.id (FreeExtension E (Fin r)))
      (fun l => (optLetter M.TX l).map FreeExtension.coeffIncl) (s + 1))
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin t) (Fin t) E)
    (ht : t ≤ s + 1) (cost : Fin g ⊕ Fin r → ℤ) :
    detOrder (M.square (OrderPrice.valuedCoefficients C cost)) =
      detOrder (twoGroupCostedPencil C cost) := by
  have ht' : t ≤ 2 * s := by have := M.states_pos; omega
  have hp' : t * hX ≤ 2 * (hX * s) := calc
    t * hX = hX * t := Nat.mul_comm t hX
    _ ≤ hX * (2 * s) := Nat.mul_le_mul_left hX ht'
    _ = 2 * (hX * s) := Nat.mul_left_comm hX 2 s
  have hp : t * hX ≤ 7 * hX * s + 1 := by
    rw [Nat.mul_assoc]
    omega
  change detOrder (letterPencilLaur (activeXCoeffs (OrderPrice.valuedCoefficients C cost) M.Y)) = _
  rw [detOrder_activeXCoeffs_eq_twoGroup_swap M.split M.constMap M.split_const M.Y M.split_pos
    M.hX_pos M.passive hp _ M.TX M.active ht hRational ht, detOrder_twoGroupPencilLaur_swap,
    OrderPrice.twoGroupPencilLaur_valued]

/-- A selected inverse scalar gives the difference of the normalized determinant
orders of its border and its full defining square. The reply is infinite exactly
when the two-group border is singular. -/
theorem scalarOrder_detOrder_relation
    (hRational : PreservesFullness (RingHom.id (FreeExtension E (Fin r)))
      (fun l => (optLetter M.TX l).map FreeExtension.coeffIncl) (s + 1))
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) E)
    (cost : Fin g ⊕ Fin r → ℤ) (u v : Fin s → E)
    (J : (Matrix (Fin s) (Fin s) (Laur (MNSeries (CostGroup (Fin g) 0) D)))ˣ)
    (hJ : J.val = M.square (OrderPrice.valuedCoefficients C cost)) :
    let a := ordL (genericScalarOutput J
      (mapL (algebraMap E D) ∘ MNSeries.C ∘ u) (mapL (algebraMap E D) ∘ MNSeries.C ∘ v))
    let A := twoGroupCostedPencil C cost
    let B := twoGroupCostedPencil (productOrderBorder C u v) cost
    a = detOrder B - detOrder A ∧ (a = ⊤ ↔ ¬ IsUnit B) := by
  dsimp only
  let a := ordL (genericScalarOutput J
    (mapL (algebraMap E D) ∘ MNSeries.C ∘ u) (mapL (algebraMap E D) ∘ MNSeries.C ∘ v))
  let A := twoGroupCostedPencil C cost
  let B := twoGroupCostedPencil (productOrderBorder C u v) cost
  obtain ⟨d, hd⟩ := exists_isOrdDet J.isUnit
  have hA : detOrder A = (d : WithTop ℤ) := by
    rw [← M.square_detOrder_eq_costed hRational C (Nat.le_succ s) cost, ← hJ, detOrder_eq_finite hd]
  have hB : detOrder B = (d : WithTop ℤ) + a := by
    rw [← M.square_detOrder_eq_costed hRational (productOrderBorder C u v) le_rfl cost,
      M.weightedBorder_detOrder C cost u v J hJ, detOrder_eq_finite hd]
  change a = detOrder B - detOrder A ∧ (a = ⊤ ↔ ¬ IsUnit B)
  refine ⟨?_, ?_⟩
  · have hdCancel : (d : WithTop ℤ) + -(d : WithTop ℤ) = 0 := by
      rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
      simp
    rw [hB, hA, sub_eq_add_neg, add_comm (d : WithTop ℤ) a, add_assoc, hdCancel, add_zero]
  · rw [← detOrder_eq_top_iff, hB, WithTop.add_eq_top, or_iff_right WithTop.coe_ne_top]

variable [DecidableEq E]

/-- The scalar row-list algorithm returns the normalized determinant differences
from one shared full square. -/
theorem scalarOrders_eq_detOrderDeltas
    (hRational : PreservesFullness (RingHom.id (FreeExtension E (Fin r)))
      (fun l => (optLetter M.TX l).map FreeExtension.coeffIncl) (s + 1))
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) E)
    (width : ℕ) (costX : Fin g → ℤ) (costY : Fin r → ℤ)
    (hCostX : ∀ i, |costX i| < (2 : ℤ) ^ width) (hCostY : ∀ j, |costY j| < (2 : ℤ) ^ width)
    (v : Fin s → E) (rows : List (Fin s → E))
    (hBase : productBaseFull C M.TX M.TY M.eX M.eY = true) :
    let cost := Sum.elim costX costY
    productScalarOrders C M.TX M.TY M.eX M.eY width costX costY v rows = some
      (rows.map (fun u => detOrder (twoGroupCostedPencil (productOrderBorder C u v) cost) -
        detOrder (twoGroupCostedPencil C cost))) := by
  dsimp only
  have hFull := (M.constantTest C (Nat.le_succ s)).mp hBase
  obtain ⟨J, hJ⟩ := (M.run_correct C 0 v width costX costY hCostX hCostY hFull).1
  rw [M.scalarOrders_correct C width costX costY hCostX hCostY v rows hBase J hJ]
  congr 1
  exact List.map_congr_left (fun u _ =>
    (M.scalarOrder_detOrder_relation hRational C (Sum.elim costX costY) u v J hJ).1)

end Counting.FixedJoin.ProductScalarModel

