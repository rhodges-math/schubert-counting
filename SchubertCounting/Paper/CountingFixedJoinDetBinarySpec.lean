module

public import SchubertCounting.Paper.CountingFixedJoinDetBinaryCode
public import SchubertCounting.Paper.CountingFixedJoinComputedModel
public import SchubertCounting.Paper.CountingFixedJoinDetOrderModelSpec
public import SchubertCounting.Paper.CountingOrderPriceRescale

/-! # Exact signed output on the binary determinant port -/

@[expose] public section

namespace Counting.FixedJoin

open CentralMultivar Complexity Matrix FPLinearAlgebra LinearProgramming OrderDigitPort SkewFields

noncomputable section

attribute [local irreducible] cycS

/-- The cyclic coefficient ring with adjoined central rational variables is a division ring. -/
local instance detBinaryCyclicFractionDivisionRing (k ι : Type*) [Field k] [Fintype ι]
    (m : ℕ) : DivisionRing (Frac (RationalCyclicDivision k m) ι) :=
  foldedFractionDivisionRing (RationalCyclicDivision k m) ι

private local instance splitLaurField (k : Type*) [Field k] (m : ℕ) :
    Field (Laur (RationalVarField k (Fin (m + 1)))) :=
  Laurent.instField (RationalVarField k (Fin (m + 1)))

private local instance splitVarField (k ι : Type*) [Field k] (m : ℕ) :
    Field (RationalVarField (Laur (RationalVarField k (Fin (m + 1)))) ι) :=
  inferInstanceAs (Field (FractionRing (MvPolynomial ι (Laur (RationalVarField k (Fin (m + 1)))))))

/-- One extra bit fits every two's-complement input, including the old minimum
and the empty word. -/
theorem productDetCost_fits_extra (x : List Bool) : Fits (x.length + 1) (wordInt x) := by
  cases hl : x.length with
  | zero =>
      have he : x = [] := List.eq_nil_of_length_eq_zero hl
      subst x
      unfold Fits
      decide
  | succ w =>
      have hn : binValLE x < 2 ^ (w + 1) := by simpa only [hl] using binValLE_lt x
      have hb : (binValLE x : ℤ) < 2 ^ (w + 1) := by exact_mod_cast hn
      have hSign : msb x = decide ((2 : ℕ) ^ w ≤ binValLE x) := by
        rw [← congrArg msb (toBitsLE_binValLE x), hl, msb_toBitsLE_succ w _ hn]
      rw [Fits, Nat.add_sub_cancel, wordInt, hSign, hl]
      by_cases h : (2 : ℕ) ^ w ≤ binValLE x
      · have hp : (0 : ℤ) < binValLE x := by
          have hn : 0 < binValLE x := (by positivity : 0 < (2 : ℕ) ^ w).trans_le h
          exact_mod_cast hn
        rw [ite_eq_left (decide_eq_true h), abs_lt]
        exact ⟨by linarith, by linarith⟩
      · rw [ite_eq_right (by simpa using h), abs_of_nonneg (by positivity)]
        exact hb

private theorem productDetCostExtendS_read (A : List Bool) (W start n : ℕ) (u : ℕ → ℤ)
    (hRead : ∀ i < n, wordInt (blockOf W A (start + i)) = u i) :
    productDetCostExtendS A W start n = vecStr (W + 1) u n := by
  unfold productDetCostExtendS vecStr
  exact List.flatMap_congr fun i hi => congrArg (word (W + 1)) (hRead i (List.mem_range.mp hi))

/-- The binary port is exact for costs specified by decoding the input words.
This covers every signed word at its given width. -/
theorem productDetBinaryRunS_decodedCosts (q : List Bool)
    (C : Option (Fin (firstLetters q) ⊕ Fin (secondLetters q)) →
      Matrix (Fin (OrderDigitPort.size q)) (Fin (OrderDigitPort.size q)) (ZMod 2))
    (a : Fin (firstLetters q) ⊕ Fin (secondLetters q) → ℤ)
    (hRead : CoefficientReadback C (coefficientTable q))
    (hCosts : ∀ i, wordInt (blockOf (costWidth q) (costWords q) (finSumFinEquiv i).val) = a i) :
    orderValue (productDetBinaryRunS q) = detOrder (twoGroupCostedPencil C a) := by
  let s := OrderDigitPort.size q
  let g := firstLetters q
  let r := secondLetters q
  let W := costWidth q
  by_cases hz : s = 0
  · have hEmpty : IsEmpty (Fin s) := by rw [hz]; infer_instance
    have hOrder : detOrder (twoGroupCostedPencil C a) = 0 := detOrder_empty _
    rw [productDetBinaryRunS]
    dsimp only
    rw [ite_eq_left hz, hOrder]
    exact orderValue_output (some 0) (by simp [Fits])
  have hs : 0 < s := Nat.pos_of_ne_zero hz
  let F := foldedBinaryTable.code
  let φ : ZMod 2 →+* F.K q := FPNormRank.sampleBinaryTableEmbed q
  let C₀ := fun t => (C t).map φ
  have hv := foldedBinaryTable_valid q
  let _ : Finite (detBinaryFirst.base.code.K q) :=
    Finite.of_injective (foldedBinaryTable.absoluteBasis hv).equivFun
      (foldedBinaryTable.absoluteBasis hv).equivFun.injective
  obtain ⟨m, M, hX, hY, hEX, hEY, hRational⟩ :=
    FoldedTupleShape.exists_productScalarModel detBinaryFirst detBinarySecond q rfl hv
        hs le_rfl le_rfl
  let ν := FoldedPassiveVar (detBinarySecond.active q) (m + 1)
  let _ : Algebra (detBinaryFirst.base.code.K q)
      (Frac (RationalCyclicDivision (detBinaryFirst.base.code.K q) m) ν) :=
    foldedCyclicFractionAlgebra (ι := ν) (detBinaryFirst.base.code.K q) m
  let aX (i : ℕ) : ℤ := if hi : i < g then a (.inl ⟨i, hi⟩) else 0
  let aY (i : ℕ) : ℤ := if hi : i < r then a (.inr ⟨i, hi⟩) else 0
  have hGroupX (i : ℕ) (hi : i < g) : wordInt (blockOf W (costWords q) (0 + i)) = aX i := by
    have he := hCosts (.inl ⟨i, hi⟩)
    simpa [aX, hi, finSumFinEquiv_apply_left] using he
  have hGroupY (i : ℕ) (hi : i < r) : wordInt (blockOf W (costWords q) (g + i)) = aY i := by
    have he := hCosts (.inr ⟨i, hi⟩)
    simpa [aY, hi, finSumFinEquiv_apply_right] using he
  have hFitsX (i : Fin g) : Fits (W + 1) (aX i.val) := by
    rw [← hGroupX i.val i.isLt]
    simpa only [length_blockOf] using
        productDetCost_fits_extra (blockOf W (costWords q) (0 + i.val))
  have hFitsY (i : Fin r) : Fits (W + 1) (aY i.val) := by
    rw [← hGroupY i.val i.isLt]
    simpa only [length_blockOf] using
        productDetCost_fits_extra (blockOf W (costWords q) (g + i.val))
  have hShape : detBinaryShape q = productShapeOf (l := g) (r := r) M.eX M.eY := by
    change ProductJoinCodeShape.mk g r (detBinaryFirst.tupleSize q)
        (detBinarySecond.tupleSize q) 0 0 =
      ProductJoinCodeShape.mk g r (detBinaryFirst.tupleSize q) (detBinarySecond.tupleSize q)
          M.eX.val M.eY.val
    rw [hEX, hEY]
  have hAff : FPNormRank.samplePortAffineCode s g r (coefficientTable
      q) = productAffineCode F C₀ := by
    rw [FPNormRank.samplePortAffineCode_eq q C hRead]
    rfl
  have hCostEq : Sum.elim (fun i : Fin g => aX i.val) (fun j : Fin r => aY j.val) = a := by
    funext i
    rcases i with i | i <;> simp [aX, aY]
  have hMap : detOrder (twoGroupCostedPencil C₀ a) = detOrder (twoGroupCostedPencil C a) :=
    OrderPrice.detOrder_twoGroupCosted_extend φ C a
  obtain ⟨he, hFit⟩ :=
      M.packedDetOrder_enc detBinaryFirst.base.code W aX aY hFitsX hFitsY hRational C₀
  have hValue : detOrder (twoGroupCostedPencil C₀
      (Sum.elim (fun i : Fin g => aX i.val) (fun j : Fin r => aY j.val))) =
        detOrder (twoGroupCostedPencil C a) := by
    rw [hCostEq, hMap]
  let U := productDetWordWidth (productShapeOf (l := g) (r := r) M.eX M.eY) s W
  have hPacket : productDetBinaryPacketS q =
      productScalarRowCode U (some (detOrder (twoGroupCostedPencil C a))) := by
    dsimp only [productDetBinaryPacketS]
    rw [hAff, hX, hY, hShape,
      productDetCostExtendS_read _ _ _ _ _ hGroupX,
      productDetCostExtendS_read _ _ _ _ _ hGroupY]
    exact he.trans (congrArg (fun d => productScalarRowCode U (some d)) hValue)
  rw [productDetBinaryRunS]
  dsimp only
  rw [ite_eq_right hz, hPacket]
  cases hd : detOrder (twoGroupCostedPencil C a) using WithTop.recTopCoe with
  | top =>
      change orderValue (output s W none) = ⊤
      exact orderValue_output none (by simp)
  | coe d =>
      change orderValue (pair [true] (word U d)) = (d : WithTop ℤ)
      simp [orderValue, readOutput]
      change some (wordInt (word U d)) = some d
      rw [wordInt_word (show Fits U d from hFit d (hValue.trans hd))]

end

end Counting.FixedJoin
