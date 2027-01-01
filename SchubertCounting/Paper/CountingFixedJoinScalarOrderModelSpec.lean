module

public import SchubertCounting.Paper.CountingFixedJoinScalarOrderSpec
public import SchubertCounting.Paper.CountingFixedJoinScalarRunCodeSpec
public import SchubertCounting.Paper.CountingFixedJoinProductScalarCorrect

/-! # Exact packed scalar evaluation through the signed product model -/

@[expose] public section

namespace Counting.FixedJoin.ProductScalarModel

open FPLinearAlgebra LinearProgramming Matrix SkewFields

variable (F : FieldCode)
variable {z : List Bool} {l r s hX hY h : ℕ} {D S : Type}
  [DivisionRing D] [Field S] [Algebra (F.K z) D]
variable (M : ProductScalarModel (F.K z) D S (Fin l) (Fin r) s hX hY h)

/-- The cost of an index in `Fin n`, read from a cost function on the natural numbers. -/
abbrev ordinalCost {n : ℕ} (cost : ℕ → ℤ) (i : Fin n) : ℤ := cost i.val

/-- The packed signed run supplies the exact finite typed oracle result and its
signed storage bound on every full row-border branch. -/
theorem packedScalarRunMatches
    (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (F.K z))
    (width : ℕ) (costX costY : ℕ → ℤ) (v : Fin s → F.K z)
    (hCostX : ∀ i : Fin l, Fits (width + 1) (costX i.val))
    (hCostY : ∀ j : Fin r, Fits (width + 1) (costY j.val)) :
    ProductScalarRunMatches F C M.TX M.TY M.eX M.eY width (ordinalCost costX) (ordinalCost costY)
      (vecStr (width + 1) costX l) (vecStr (width + 1) costY r) v := by
  intro u hBase hBorder
  obtain ⟨J₀, hJ₀⟩ := (M.constantTest C (Nat.le_succ s)).mp hBase
  have hFull : IsUnit (M.square (constantLaurentCoeffs C)) := hJ₀ ▸ J₀.isUnit
  have hNonzero := (M.borderTest C u v J₀ hJ₀).mp hBorder
  obtain ⟨a, next, hRun, hOrder, hRep, hFits⟩ :=
    M.signedRunS_enc F C u v width costX costY hCostX hCostY hFull hNonzero
  let R := OrderPrice.valuedCoefficients C (Sum.elim (ordinalCost costX) (ordinalCost costY))
  let u₀ : Fin s → Laur (F.K z) := MNSeries.C ∘ u
  let v₀ : Fin s → Laur (F.K z) := MNSeries.C ∘ v
  have hSquare : IsUnit (M.square R) :=
    (M.run_correct C u v width (ordinalCost costX) (ordinalCost costY) hCostX hCostY hFull).1
  obtain ⟨J, hJ⟩ := hSquare
  let f := genericScalarOutput J
    (mapL (algebraMap (F.K z) D) ∘ u₀) (mapL (algebraMap (F.K z) D) ∘ v₀)
  have hf : f ≠ 0 := fun hz => ProductHasOrder.base_ne_zero hOrder
    ((M.base_zero_iff R u₀ v₀ J hJ).mpr hz)
  have ha : a = ordZ f := hOrder.unique (M.hasOrder R u₀ v₀ J hJ hf)
  have hNext : (next.order : WithTop ℤ) = ordL f :=
    (congrArg (fun x : ℤ => (x : WithTop ℤ)) (hRep.1.trans ha)).trans (ordL_of_ne hf).symm
  have hTyped := M.scalarOrders_correct C width (ordinalCost costX) (ordinalCost costY)
    hCostX hCostY v [u] hBase J hJ
  exact ⟨next, hTyped.trans (congrArg (fun a : WithTop ℤ => some [a]) hNext.symm),
    hRun, hRep.1.symm ▸ hFits⟩

/-- For a finite typed result, the payload encodes the signed order within
its advertised output width. -/
theorem packedRowOrder_finite
    (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (F.K z))
    (width : ℕ) (costX costY : ℕ → ℤ) (v : Fin s → F.K z)
    (hCostX : ∀ i : Fin l, Fits (width + 1) (costX i.val))
    (hCostY : ∀ j : Fin r, Fits (width + 1) (costY j.val)) (u : Fin s → F.K z) {a : ℤ}
    (hTyped : productScalarOrders C M.TX M.TY M.eX M.eY width
      (ordinalCost costX) (ordinalCost costY) v [u] = some [↑a]) :
    let d := productShapeOf (l := l) (r := r) M.eX M.eY
    let W := width + 1
    let U := scalarProductWordWidth d s W
    productRowOrderS F z (productAffineCode F C) (FPNormRank.subCode F z l hX M.TX)
        (FPNormRank.subCode F z r hY M.TY)
      (productVectorCode F u) (productVectorCode F v) (vecStr W costX l) (vecStr W costY r) d s W =
      [true, true] ++ word U a ∧ Fits U a :=
  productRowOrderS_finite_of_run F C M.TX M.TY M.eX M.eY width (ordinalCost costX)
      (ordinalCost costY)
    (vecStr (width + 1) costX l) (vecStr (width + 1) costY r) v u
    (M.packedScalarRunMatches F C width costX costY v hCostX hCostY) hTyped

/-- The packed shared-square scalar query returns the encoded typed list. -/
theorem packedRowOrders_correct
    (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (F.K z))
    (width : ℕ) (costX costY : ℕ → ℤ) (v : Fin s → F.K z)
    (hCostX : ∀ i : Fin l, Fits (width + 1) (costX i.val))
    (hCostY : ∀ j : Fin r, Fits (width + 1) (costY j.val)) (rows : List (Fin s → F.K z)) :
    let d := productShapeOf (l := l) (r := r) M.eX M.eY
    let W := width + 1
    let U := scalarProductWordWidth d s W
    productRowOrdersS F z (productAffineCode F C) (FPNormRank.subCode F z l hX M.TX)
        (FPNormRank.subCode F z r hY M.TY)
      (productRowsCode F rows) (productVectorCode F v) (vecStr W costX l) (vecStr W costY r) d s
          W rows.length =
      productScalarOrdersCode U (productScalarOrders C M.TX M.TY M.eX M.eY width
        (ordinalCost costX) (ordinalCost costY) v rows) :=
  productRowOrdersS_enc_of_run F C M.TX M.TY M.eX M.eY width (ordinalCost costX) (ordinalCost costY)
    (vecStr (width + 1) costX l) (vecStr (width + 1) costY r) v rows
    (M.packedScalarRunMatches F C width costX costY v hCostX hCostY)

end Counting.FixedJoin.ProductScalarModel