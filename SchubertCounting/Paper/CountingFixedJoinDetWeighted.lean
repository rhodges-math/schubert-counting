module

public import SchubertCounting.Paper.CountingFixedJoinDetGeneric
public import SchubertCounting.Paper.CountingFixedJoinDetRankGap
public import SchubertCounting.Paper.CountingFixedJoinDetSwap
public import SchubertCounting.Paper.CountingOrderPriceCentralFullness
public import SchubertCounting.Paper.CountingOrderSignedMinimum

/-! # Signed determinant correctness and the ordinary substitution minimum -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E D K : Type} [Field E] [DecidableEq E] [DivisionRing D] [Field K] [Algebra E D]
  {s g r hX hY h active passive fixed rational : ℕ}

variable (ρ : D →+* Matrix (Fin h) (Fin h) K)
  (ψ : E →+* K) (hφ : ∀ a, ρ ((algebraMap E D) a) = Matrix.scalar (Fin h) (ψ a))
  (Y : Fin r → D) (hh : 0 < h)
  (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) E)
  (TX : Fin g → Matrix (Fin hX) (Fin hX) E) (TY : Fin r → Matrix (Fin hY) (Fin hY) E)
  (eX : Fin hX) (eY : Fin hY) (costX : Fin g → ℤ) (costY : Fin r → ℤ)
  (hActive : PreservesFullness (RingHom.id D)
      (fun l => (optLetter TX l).map (algebraMap E D)) active)
  (ha : s ≤ active)
  (hPassive : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) passive)
  (hp : s * hX ≤ passive)
  (hFixed : PreservesFullness (RingHom.id E) (optLetter TY) fixed)
  (hf : s * hX ≤ fixed)
  (hRational : PreservesFullness (RingHom.id (FreeExtension E (Fin r)))
    (fun l => (optLetter TX l).map FreeExtension.coeffIncl) rational)
  (hr : s ≤ rational)

local notation "W" => OrderPrice.valuedCoefficients C (Sum.elim costX costY)
local notation "A" => letterPencilLaur (activeXCoeffs W Y)

include ρ ψ hφ hh hActive ha hPassive hp hFixed hf hRational hr in
/-- The unweighted base test detects fullness of the signed active pencil over the
passive division-ring model. -/
theorem productBaseFull_iff_activeCosted :
    productBaseFull C TX TY eX eY = true ↔ IsUnit A := by
  let C₀ (l : Option (Fin g ⊕ Fin r)) := (C l).map (MNSeries.C : E →+* Laur E)
  let C' (l : Option (Fin r ⊕ Fin g)) := C (l.map (Equiv.sumComm (Fin r) (Fin g)))
  have hx := Nat.zero_lt_of_lt eX.isLt
  have hy := Nat.zero_lt_of_lt eY.isLt
  have hConst : IsUnit (productJoinPencil C TX TY eX eY (.base, .base)) ↔
      IsUnit (productLaurPencil C₀ TX TY eX eY (.base, .base)) := by
    rw [productLaurPencil_constants]
    exact (OrderPrice.isUnit_matrix_map_divisionRing (MNSeries.C : E →+* Laur E) _).symm
  have hBase : IsUnit (productLaurPencil C₀ TX TY eX eY (.base, .base)) ↔
      IsUnit (letterPencilLaur (activeXCoeffs C₀ Y)) := by
    apply not_iff_not.mp
    rw [← detOrder_eq_top_iff, ← detOrder_eq_top_iff,
      detOrder_productLaurPencil_base ρ ψ hφ Y hh hPassive hp C₀ TX TY eX eY hActive ha hFixed hf]
    change scaleDetOrder (hY * hX) _ = scaleDetOrder (hY * hX) ⊤ ↔ _ = ⊤
    exact (scaleDetOrder_injective_of_pos (Nat.mul_pos hy hx)).eq_iff
  have hSwitch (B : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) (Laur E)) :
      IsUnit (letterPencilLaur (activeXCoeffs B Y)) ↔
        IsUnit (twoGroupPencilLaur (swapProductCoeffs B)) := by
    apply not_iff_not.mp
    rw [← detOrder_eq_top_iff, ← detOrder_eq_top_iff,
      detOrder_activeXCoeffs_eq_twoGroup_swap ρ ψ hφ Y hh hx hPassive hp B TX hActive
          ha hRational hr]
  have hZero : swapProductCoeffs C₀ = OrderPrice.valuedCoefficients C' (fun _ => 0) := by
    funext l
    refine Matrix.ext fun i j => ?_
    rcases l with _ | (l | l) <;>
        simp [C₀, C', swapProductCoeffs, OrderPrice.valuedCoefficients, piPow_zero]
  have hWeight : swapProductCoeffs W = OrderPrice.valuedCoefficients C' (Sum.elim costY costX) := by
    funext l
    rcases l with _ | (l | l) <;> rfl
  rw [productBaseFull_eq_true, hConst, hBase, hSwitch C₀, hSwitch W, hZero, hWeight]
  simp only [OrderPrice.twoGroupPencilLaur_valued, OrderPrice.twoGroupCosted_full_iff]

include ρ ψ hφ hh hActive ha hPassive hp hFixed hf hRational hr in
/-- Every prefix has the signed fullness decision required by the determinant loop. -/
theorem productBaseFull_prefix_iff_activeCosted {j : ℕ} (pre : OrderPrefix s j)
    (hj : j ≤ s) :
    productBaseFull (pre.coefficients C) TX TY eX eY = true ↔
      IsUnit ((A).submatrix pre.row pre.col) := by
  have hL (l : Option (Fin g)) :
      activeXCoeffs (OrderPrice.valuedCoefficients (pre.coefficients C)
          (Sum.elim costX costY)) Y l =
        (activeXCoeffs W Y l).submatrix pre.row pre.col := by
    cases l <;> rfl
  have hA : letterPencilLaur (activeXCoeffs
      (OrderPrice.valuedCoefficients (pre.coefficients C) (Sum.elim costX costY)) Y) =
      (A).submatrix pre.row pre.col := by
    rw [funext hL]
    rfl
  rw [← hA]
  exact productBaseFull_iff_activeCosted ρ ψ hφ Y hh (pre.coefficients C) TX TY eX eY costX costY
    hActive (hj.trans ha) hPassive ((Nat.mul_le_mul_right hX hj).trans hp) hFixed
    ((Nat.mul_le_mul_right hX hj).trans hf) hRational (hj.trans hr)

variable [Finite E] (width : ℕ)

include ρ ψ hφ hh hActive ha hPassive hp hFixed hf hRational hr in
/-- All determinant-loop obligations follow from the fixed substitution certificates
and the singleton signed scalar query for a prefix whose inverse is available. -/
theorem productDetOrder_weighted_correct
    (hScalar : ∀ {j} (pre : OrderPrefix s (j + 1)),
      Function.Injective pre.row → Function.Injective pre.col →
      ∀ (I : Matrix (Fin (j + 1)) (Fin (j + 1)) (Laur (MNSeries (CostGroup (Fin g) 0) D))),
      (A).submatrix pre.row pre.col * I = 1 →
      let v : Fin (j + 1) → E := Pi.single (Fin.last j) 1
      productScalarOrders (pre.coefficients C) TX TY eX eY width costX costY v [v] =
        some [ordL (I (Fin.last j) (Fin.last j))]) :
    productDetOrder C TX TY eX eY width costX costY =
      some (detOrder (twoGroupCostedPencil C (Sum.elim costX costY))) := by
  have hFull {j} (pre : OrderPrefix s j) (hRow : Function.Injective pre.row) :
      productBaseFull (pre.coefficients C) TX TY eX eY = true ↔
        IsUnit ((A).submatrix pre.row pre.col) :=
    productBaseFull_prefix_iff_activeCosted ρ ψ hφ Y hh C TX TY eX eY costX costY
      hActive ha hPassive hp hFixed hf hRational hr pre
      (by simpa using Fintype.card_le_of_injective pre.row hRow)
  have hModel : ProductDetOrderModel C TX TY eX eY width costX costY A :=
    ⟨fun pre hRow _ => hFull pre hRow, hScalar⟩
  have hSearch : productBaseFull C TX TY eX eY = true → ProductPrefixSearchSpec C TX TY eX eY :=
    productPrefixSearchSpec_of_fullness C TX TY eX eY (activeXCoeffs W Y)
      hActive ha (fun pre hRow _ => hFull pre hRow)
  rw [productDetOrder_correct C TX TY eX eY width costX costY A hModel hSearch,
    detOrder_activeXCoeffs_eq_twoGroup_swap ρ ψ hφ Y hh (Nat.zero_lt_of_lt eX.isLt)
      hPassive hp W TX hActive ha hRational hr,
    detOrder_twoGroupPencilLaur_swap, OrderPrice.twoGroupPencilLaur_valued]

end Counting.FixedJoin
