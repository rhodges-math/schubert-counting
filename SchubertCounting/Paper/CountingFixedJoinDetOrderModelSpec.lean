module

public import SchubertCounting.Paper.CountingFixedJoinDetOrderCodeSpec
public import SchubertCounting.Paper.CountingFixedJoinDetSigned
public import SchubertCounting.Paper.CountingFixedJoinScalarOrderModelSpec

/-! # Correctness of the executable determinant algorithm at the fixed tuple model -/

@[expose] public section

namespace Counting.FixedJoin.ProductScalarModel

open Matrix FPLinearAlgebra LinearProgramming SkewFields

variable (F : FieldCode) {z : List Bool} {g r s hX hY h : ℕ} {D S : Type}
  [DivisionRing D] [Field S] [Algebra (F.K z) D]
  (M : ProductScalarModel (F.K z) D S (Fin g) (Fin r) s hX hY h)

local notation "shape" => productShapeOf (l := g) (r := r) M.eX M.eY
local notation "X" => FPNormRank.subCode F z g hX M.TX
local notation "Y" => FPNormRank.subCode F z r hY M.TY

variable (width : ℕ) (costX costY : ℕ → ℤ)
/-- The cost of `i : Fin n`, read from a cost sequence indexed by `ℕ`. -/
abbrev detOrdinalCost {n : ℕ} (cost : ℕ → ℤ) (i : Fin n) : ℤ := cost i.val

local notation "WX" => detOrdinalCost (n := g) costX
local notation "WY" => detOrdinalCost (n := r) costY
local notation "CX" => vecStr (width + 1) costX g
local notation "CY" => vecStr (width + 1) costY r

variable (hFitsX : ∀ i : Fin g, Fits (width + 1) (costX i.val))
  (hFitsY : ∀ j : Fin r, Fits (width + 1) (costY j.val))

include hFitsX hFitsY in
/-- The computed scalar model validates the row packet at every proper determinant prefix. -/
theorem packedDetScalarCodeSpec :
    ProductDetScalarCodeSpec F M.TX M.TY M.eX M.eY CX CY width WX WY s := by
  intro t ht hts C v a hTyped
  have he := (M.restrict ht hts).packedRowOrder_finite F C width costX costY v hFitsX
      hFitsY v hTyped
  simpa only [ProductScalarModel.restrict] using he.symm

variable [Finite (F.K z)]
variable (hRational : PreservesFullness (RingHom.id (FreeExtension (F.K z) (Fin r)))
  (fun l => (optLetter M.TX l).map FreeExtension.coeffIncl) (s + 1))
variable (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) (F.K z))

local notation "B" => productAffineCode F C
local notation "encoded" => productDetOrderS F z B X Y CX CY shape s width

include hFitsX hFitsY hRational in
/-- The serialized determinant returns the canonical finite or infinite order packet
of the signed generic pencil. -/
theorem packedDetOrder_enc :
    encoded = productScalarRowCode (productDetWordWidth shape s width)
        (some (Counting.detOrder (twoGroupCostedPencil C (Sum.elim WX WY)))) ∧
      ∀ a : ℤ, Counting.detOrder (twoGroupCostedPencil C (Sum.elim WX WY)) = ↑a →
        Fits (productDetWordWidth shape s width) a := by
  have hCostX (i : Fin g) : |costX i.val| < (2 : ℤ) ^ width := by simpa [Fits] using hFitsX i
  have hCostY (j : Fin r) : |costY j.val| < (2 : ℤ) ^ width := by simpa [Fits] using hFitsY j
  exact productDetOrderS_enc_of_typed F C M.TX M.TY M.eX M.eY CX CY width WX WY
    (M.packedDetScalarCodeSpec F width costX costY hFitsX hFitsY)
    (M.detOrder_correct hRational C width WX WY hCostX hCostY)

end Counting.FixedJoin.ProductScalarModel
