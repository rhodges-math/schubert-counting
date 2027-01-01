module

public import SchubertCounting.Paper.CountingFixedJoinDetOrderCode
public import SchubertCounting.Paper.CountingFixedJoinDetPrefixRead

/-! # Exact packed determinant steps with a scalar order encoding contract -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix FPLinearAlgebra LinearProgramming

variable (F : FieldCode) {z : List Bool} {l r hX hY s j : ℕ}

/-- A finite typed singleton query gives the signed payload of the serialized scalar
routine. The raw cost packets include the sign bit. -/
def ProductDetScalarCodeSpec
    (TX : Fin l → Matrix (Fin hX) (Fin hX) (F.K z))
    (TY : Fin r → Matrix (Fin hY) (Fin hY) (F.K z))
    (eX : Fin hX) (eY : Fin hY) (CX CY : List Bool)
    (width : ℕ) (costX : Fin l → ℤ) (costY : Fin r → ℤ) (bound : ℕ) : Prop :=
  ∀ {t : ℕ}, 0 < t → t ≤ bound →
    ∀ (B : Option (Fin l ⊕ Fin r) → Matrix (Fin t) (Fin t) (F.K z))
    (v : Fin t → F.K z) {d : ℤ},
    productScalarOrders B TX TY eX eY width costX costY v [v] = some [(d : WithTop ℤ)] →
    let shape := productShapeOf (l := l) (r := r) eX eY
    let U := scalarProductWordWidth shape t (width + 1)
    Fits U d ∧
      productRowOrderS F z (productAffineCode F B) (FPNormRank.subCode F z l hX TX)
          (FPNormRank.subCode F z r hY TY)
        (productVectorCode F v) (productVectorCode F v) CX CY shape t (width + 1) =
        [true, true] ++ word U d

/-- The stored prefix has length `s²`. -/
theorem productPrefixStoreS_length (s j : ℕ) (table : List Bool) (p : ℕ) :
    (productPrefixStoreS s j table p).length = s * s := by
  unfold productPrefixStoreS
  apply length_flatMap_range_const
  intro i
  split_ifs
  · exact length_ucode (min_le_right _ _)
  · exact length_blockOf _ _ _

/-- A packed state starts with the success bit. -/
@[simp] theorem packProductDetState_success (a rows cols : List Bool) :
    ((packProductDetState a rows cols)[0]?.getD false) = true := rfl

/-- The order word is read back from a packed state. -/
theorem packProductDetState_order (a rows cols : List Bool) (U : ℕ) (ha : a.length = U) :
    ((packProductDetState a rows cols).drop 1).take U = a := by
  change (a ++ rows ++ cols).take U = _
  rw [List.append_assoc]
  exact List.take_left' ha

private theorem packProductDetState_drop_order (a rows cols : List Bool) (U : ℕ)
    (ha : a.length = U) :
    (packProductDetState a rows cols).drop (1 + U) = rows ++ cols := by
  rw [← List.drop_drop]
  change (a ++ rows ++ cols).drop U = _
  rw [List.append_assoc]
  exact List.drop_left' ha

/-- The selected rows are read back from a packed state. -/
theorem packProductDetState_rows (a rows cols : List Bool) {U S : ℕ}
    (ha : a.length = U) (hr : rows.length = S) :
    ((packProductDetState a rows cols).drop (1 + U)).take S = rows := by
  rw [packProductDetState_drop_order a rows cols U ha]
  exact List.take_left' hr

/-- The selected columns are read back from a packed state. -/
theorem packProductDetState_cols (a rows cols : List Bool) {U S : ℕ}
    (ha : a.length = U) (hr : rows.length = S) (hc : cols.length = S) :
    ((packProductDetState a rows cols).drop (1 + U + S)).take S = cols := by
  rw [← List.drop_drop, packProductDetState_drop_order a rows cols U ha, List.drop_left' hr,
    List.take_of_length_le hc.le]

/-- The word width is monotone in the size. -/
theorem scalarProductWordWidth_mono (shape : ProductJoinCodeShape) (W : ℕ) {i j : ℕ} (h : i ≤ j) :
    scalarProductWordWidth shape i W ≤ scalarProductWordWidth shape j W := by
  unfold scalarProductWordWidth
  gcongr

/-- A selected finite pivot query gives precisely the next accumulated word and
the extended prefix tables. -/
theorem productDetStepS_enc
    (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (F.K z))
    (TX : Fin l → Matrix (Fin hX) (Fin hX) (F.K z))
    (TY : Fin r → Matrix (Fin hY) (Fin hY) (F.K z))
    (eX : Fin hX) (eY : Fin hY) (CX CY : List Bool)
    (width : ℕ) (costX : Fin l → ℤ) (costY : Fin r → ℤ)
    (hCode : ProductDetScalarCodeSpec F TX TY eX eY CX CY width costX costY s)
    (pre : OrderPrefix s j) (hjs : j + 1 ≤ s) (rows cols : List Bool)
    (hr : rows.length = s * s) (hc : cols.length = s * s) (hRead : pre.Readback rows cols)
    (p : Fin s × Fin s) (hP : selectFullPrefix pre C TX TY eX eY = some p)
    (a b : ℤ)
    (hQuery : let v : Fin (j + 1) → F.K z := Pi.single (Fin.last j) 1
      productScalarOrders ((pre.extend p).coefficients C) TX TY eX eY width costX costY v [v] =
        some [(b : WithTop ℤ)]) :
    let shape := productShapeOf (l := l) (r := r) eX eY
    let U := productDetWordWidth shape s width
    let cap := productDetStateWidth shape s width
    fitTo cap (productDetStepS F z (productAffineCode F C) (FPNormRank.subCode F z l hX TX)
      (FPNormRank.subCode F z r hY TY) CX CY shape s width j (packProductDetState
          (word U a) rows cols)) =
      packProductDetState (word U (a - b)) (productPrefixStoreS s j rows p.1.val)
        (productPrefixStoreS s j cols p.2.val) := by
  let shape := productShapeOf (l := l) (r := r) eX eY
  let U := productDetWordWidth shape s width
  let V := scalarProductWordWidth shape (j + 1) (width + 1)
  let cap := productDetStateWidth shape s width
  let X := FPNormRank.subCode F z l hX TX
  let Y := FPNormRank.subCode F z r hY TY
  let B := productAffineCode F C
  let pS := productPrefixSelectS F z B X Y rows cols shape s j
  have hSel := productPrefixSelectS_spec F C TX TY eX eY pre hRead
  change selectFullPrefix pre C TX TY eX eY =
    (if hp : pS < s * s then some (finProdFinEquiv.symm ⟨pS, hp⟩) else none) at hSel
  rw [hP] at hSel
  split at hSel
  next hp =>
    have he := Option.some.inj hSel
    have ha : pS / s = p.1.val := by rw [he]; rfl
    have hb : pS % s = p.2.val := by rw [he]; rfl
    let v : Fin (j + 1) → F.K z := Pi.single (Fin.last j) 1
    obtain ⟨hFit, hRun⟩ := hCode (Nat.succ_pos j) hjs ((pre.extend p).coefficients C) v hQuery
    have hRow : productRowOrderS F z
        (productPrefixMinorS F z B rows cols shape s j (pS / s) (pS % s))
        X Y (productPrefixPivotS F z j) (productPrefixPivotS F z j) CX CY shape
            (j + 1) (width + 1) =
        [true, true] ++ word V b := by
      rw [ha, hb, productPrefixMinorS_enc F C eX eY pre hRead p, productPrefixPivotS_enc]
      exact hRun
    have hVU : V ≤ U := (scalarProductWordWidth_mono shape (width + 1) hjs).trans
      (by unfold U productDetWordWidth; omega)
    have hDecoded : wordInt ((([true, true] ++ word V b).drop 2).take (min V U)) = b := by
      change wordInt ((word V b).take (min V U)) = b
      rw [min_eq_left hVU, List.take_of_length_le (by simp), wordInt_word hFit]
    have hFlag : (([true, true] ++ word V b)[0]?.getD false &&
        ([true, true] ++ word V b)[1]?.getD false) = true := rfl
    change fitTo cap (productDetStepS F z B X Y CX CY shape s width j
      (packProductDetState (word U a) rows cols)) = _
    rw [productDetStepS, ite_eq_left (packProductDetState_success _ _ _)]
    dsimp only
    have hRows : ((packProductDetState (word U a) rows cols).drop
        (1 + productDetWordWidth shape s width)).take (s * s) = rows :=
      packProductDetState_rows _ _ _ (length_word U a) hr
    have hCols : ((packProductDetState (word U a) rows cols).drop
        (1 + productDetWordWidth shape s width + s * s)).take (s * s) = cols :=
      packProductDetState_cols _ _ _ (length_word U a) hr hc
    rw [hRows, hCols]
    change fitTo cap (if pS < s * s then _ else _) = _
    rw [ite_eq_left hp, hRow, ite_eq_left hFlag, hDecoded,
      packProductDetState_order _ _ _ U (length_word U a), wsub_word, fitTo_word, ha, hb]
    apply fitTo_of_length
    simp [cap, packProductDetState, productDetStateWidth, productPrefixStoreS_length]
    omega
  next => cases hSel

end Counting.FixedJoin
