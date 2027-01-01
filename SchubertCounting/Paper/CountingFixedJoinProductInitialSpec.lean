module

public import SchubertCounting.Paper.CountingFixedJoinScalarOrderCode
public import SchubertCounting.Paper.CountingFixedJoinZeroOutputSpec
public import SchubertCounting.Paper.CountingFixedJoinZeroBorderSpec

/-! # The executable initial product table encodes the typed order state -/

@[expose] public section

namespace Counting.FixedJoin

open FPLinearAlgebra CanonFP Matrix

variable (F : FieldCode)
variable {z : List Bool} {l r s hX hY : ℕ}

/-- The executable initial product table is the encoding of the typed zero-cost
state, including the larger join slots and trailing zero coefficients. -/
theorem productZeroTablesS_enc
    (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (F.K z))
    (TX : Fin l → Matrix (Fin hX) (Fin hX) (F.K z))
    (TY : Fin r → Matrix (Fin hY) (Fin hY) (F.K z))
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → F.K z) (b : ℕ) :
    productZeroTablesS F z (productAffineCode F C) (FPNormRank.subCode F z l hX TX)
      (FPNormRank.subCode F z r hY TY) (productVectorCode F u) (productVectorCode F v)
      (productShapeOf (l := l) (r := r) eX eY) s (6 * b) =
      productTablesCode F (productOrderInitial C TX TY eX eY u v b).table := by
  unfold productZeroTablesS
  refine writeProductPointsS_enc F (productOrderInitial C TX TY eX eY u v b).table eX eY _ ?_
  intro x y
  let D := productShapeOf (l := l) (r := r) eX eY
  let O := productZeroOutputS F z (productAffineCode F C) (FPNormRank.subCode F z l hX TX)
    (FPNormRank.subCode F z r hY TY) (productVectorCode F u) (productVectorCode F v)
    D s x.codeIndex y.codeIndex
  let m := joinPointSizeS D.firstSize x.codeIndex
  let n := joinPointSizeS D.secondSize y.codeIndex
  change writeProductPointS F z D x.codeIndex y.codeIndex (6 * b) (fun i a t j c =>
    if t = 0 then F.ent z O (m * n) (i * n + a) (j * n + c) else F.zero z) = _
  have hm : m = x.size hX := joinPointSizeS_eq hX x
  have hn : n = y.size hY := joinPointSizeS_eq hY y
  rw [hm, hn]
  refine writeProductPointS_enc F (productOrderInitial C TX TY eX eY u v b).table eX eY x y _ ?_
  intro i j a c t
  change (if t.val = 0 then F.ent z O (x.size hX * y.size hY)
    (i.val * y.size hY + a.val) (j.val * y.size hY + c.val) else F.zero z) =
    F.enc z (if t.val = 0 then productZeroOutput C TX TY eX eY u v (x, y)
      (x.finIndex hX i, y.finIndex hY a) (x.finIndex hX j, y.finIndex hY c) else 0)
  split_ifs
  · have hO := productZeroOutputS_enc F C TX TY eX eY u v x y
    change O = _ at hO
    rw [hO, ← productFinIndex_val i a, ← productFinIndex_val j c]
    unfold congruenceMatrixCode
    rw [FieldCode.ent_matEnc (finProdFinEquiv (i, a)).isLt (finProdFinEquiv (j, c)).isLt]
    have hI : (⟨(finProdFinEquiv (i, a)).val, (finProdFinEquiv (i, a)).isLt⟩ :
        Fin (x.size hX * y.size hY)) = finProdFinEquiv (i, a) := Fin.ext rfl
    have hJ : (⟨(finProdFinEquiv (j, c)).val, (finProdFinEquiv (j, c)).isLt⟩ :
        Fin (x.size hX * y.size hY)) = finProdFinEquiv (j, c) := Fin.ext rfl
    simp only [padRect, (finProdFinEquiv (i, a)).isLt, (finProdFinEquiv (j, c)).isLt,
      and_self, dite_true, Matrix.submatrix_apply, hI, hJ, productJoinIndexEnum,
          coefficientProductIndex_pair]
  · exact F.zero_eq z

end Counting.FixedJoin