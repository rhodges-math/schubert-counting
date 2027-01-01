module

public import SchubertCounting.Paper.CountingGaussTransferSplitSeries
public import SchubertCounting.Paper.CountingTensorGaussLeading

/-! # Entry and determinant valuations in the split representation of a division ring -/

@[expose] public section

namespace Counting.GaussSeries

open SkewFields MNSeries Matrix Multiplicative

noncomputable section

variable {Γ D F c : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [DivisionRing D] [Field F] [Fintype c] [DecidableEq c]

local notation "S" => MNSeries (Multiplicative Γ) D

/-- The refined order of a nonzero element's determinant is its leading order
times the splitting dimension. -/
theorem leadingVal_splitSeries_det (φ : D →+* Matrix c c F)
    {x : S} (hx : x ≠ 0) :
    leadingVal (centralSeriesDet (splitSeriesHom φ x)) =
      Fintype.card c • leadingVal x := by
  let z := (order x).toAdd
  have hv : leadingVal x = ↑z := leadingVal_apply_of_ne hx
  have hcoeff :
      (splitSeriesHom φ x).map (fun f => f.coeff (ofAdd z)) = φ (x.coeff x.order) :=
    Matrix.ext fun i j => coeff_splitSeriesHom φ x i j x.order
  have hu : IsUnit (φ (x.coeff x.order)) :=
    (isUnit_iff_ne_zero.mpr (order_mem_support hx)).map φ
  rw [hv, ← WithTop.coe_nsmul]
  exact leadingVal_centralSeriesDet_of_full _ z
    (fun i j => hv ▸ leadingVal_le_splitSeriesHom φ x i j) (hcoeff.symm ▸ hu)

end

end Counting.GaussSeries
