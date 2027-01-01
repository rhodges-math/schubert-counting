module

public import SchubertCounting.Paper.CountingFixedJoinDetPrefixCode
public import SchubertCounting.Paper.CountingFixedJoinDetAlgorithm
public import SchubertCounting.Paper.CountingFixedJoinZeroPencilSpec
public import SchubertCounting.Paper.CountingFPImpScan

/-! # Reading the packed row and column prefixes -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix FPLinearAlgebra LinearProgramming SkewFP

variable {s j : ℕ}

/-- The occupied prefix positions read back to the prescribed rows and columns. -/
def OrderPrefix.Readback (pre : OrderPrefix s j) (rows cols : List Bool) : Prop :=
  (∀ i : Fin j, productPrefixIndexS s rows i.val = (pre.row i).val) ∧
  (∀ i : Fin j, productPrefixIndexS s cols i.val = (pre.col i).val)

private theorem productPrefixStoreS_snoc (q : Fin j → Fin s) (table : List Bool) (x : Fin s)
    (hjs : j + 1 ≤ s) (hRead : ∀ i : Fin j, productPrefixIndexS s table i.val = (q i).val)
    (i : Fin (j + 1)) :
    productPrefixIndexS s (productPrefixStoreS s j table x.val) i.val =
      (Fin.snoc (α := fun _ : Fin (j + 1) => Fin s) q x i).val := by
  rw [productPrefixIndexS, productPrefixStoreS, blockOf_flatMap _ _ _ (i.isLt.trans_le hjs)]
  · cases i using Fin.lastCases with
    | last => simp [uval_ucode]
    | cast i =>
        simp only [Fin.val_castSucc, ite_eq_right i.isLt.ne, Fin.snoc_castSucc]
        exact hRead i
  · intro k
    split_ifs
    · exact length_ucode (min_le_right _ _)
    · exact length_blockOf _ _ _

/-- Appending the chosen indices preserves readback of the extended prefix. -/
theorem OrderPrefix.Readback.extend {pre : OrderPrefix s j} {rows cols : List Bool}
    (hRead : pre.Readback rows cols) (hjs : j + 1 ≤ s) (p : Fin s × Fin s) :
    (pre.extend p).Readback (productPrefixStoreS s j rows p.1.val)
      (productPrefixStoreS s j cols p.2.val) :=
  ⟨productPrefixStoreS_snoc pre.row rows p.1 hjs hRead.1,
    productPrefixStoreS_snoc pre.col cols p.2 hjs hRead.2⟩

private theorem productPrefixNextIndex_value (q : Fin j → Fin s) (table : List Bool)
    (hRead : ∀ i : Fin j, productPrefixIndexS s table i.val = (q i).val)
    (x : Fin s) (i : Fin (j + 1)) :
    (if i.val = j then x.val else productPrefixIndexS s table i.val) =
      (Fin.snoc (α := fun _ : Fin (j + 1) => Fin s) q x i).val := by
  cases i using Fin.lastCases with
  | last => simp
  | cast i =>
      simp only [Fin.val_castSucc, ite_eq_right i.isLt.ne, Fin.snoc_castSucc, hRead]

variable (F : FieldCode) {z : List Bool} {l r hX hY : ℕ}

/-- The extracted coefficients are the canonical code of the bordered square. -/
theorem productPrefixMinorS_enc (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (F.K z))
    (eX : Fin hX) (eY : Fin hY) (pre : OrderPrefix s j) {rows cols : List Bool}
    (hRead : pre.Readback rows cols) (p : Fin s × Fin s) :
    productPrefixMinorS F z (productAffineCode F C) rows cols
        (productShapeOf (l := l) (r := r) eX eY)
      s j p.1.val p.2.val = productAffineCode F ((pre.extend p).coefficients C) := by
  unfold productPrefixMinorS
  conv_rhs => unfold productAffineCode FPNormRank.subCode
  refine List.flatMap_congr fun t ht => ?_
  let n := j + 1
  let nn := n * n
  have ht' : t < (l + r + 1) * nn := List.mem_range.mp ht
  have hL : t / nn < l + r + 1 := div_lt_of_lt_mul' ht'
  have ht'' : t % nn < n * n := mod_lt_of_lt_mul' ht'
  have hi : t % nn / n < n := div_lt_of_lt_mul' ht''
  have hj : t % nn % n < n := mod_lt_of_lt_mul' ht''
  let i : Fin (j + 1) := ⟨t % nn / n, hi⟩
  let k : Fin (j + 1) := ⟨t % nn % n, hj⟩
  let a : Fin (l + r + 1) := ⟨t / nn, hL⟩
  change fitTo (F.w z) (affineCoefficientS F z (productAffineCode F C) s a.val
      (if i.val = j then p.1.val else productPrefixIndexS s rows i.val)
      (if k.val = j then p.2.val else productPrefixIndexS s cols k.val)) = _
  rw [productPrefixNextIndex_value pre.row rows hRead.1 p.1 i,
    productPrefixNextIndex_value pre.col cols hRead.2 p.2 k]
  change fitTo (F.w z) (affineCoefficientS F z (productAffineCode F C) s a.val
    ((pre.extend p).row i).val ((pre.extend p).col k).val) = _
  rw [affineCoefficientS_productAffineCode F C a ((pre.extend p).row i) ((pre.extend p).col k),
    fitTo_of_length (F.length_enc _ _)]
  change _ = F.enc z (FPNormRank.yAt ((pre.extend p).coefficients C ∘ productAffineLetterEnum l r)
    a.val i.val k.val)
  rw [FPNormRank.yAt, dite_eq_left (show a.val < l + r + 1 ∧ i.val < j + 1 ∧ k.val < j + 1 from
    ⟨hL, hi, hj⟩)]
  rfl

private theorem productPrefixFreshS_iff (pre : OrderPrefix s j) {rows cols : List Bool}
    (hRead : pre.Readback rows cols) (p : Fin s × Fin s) :
    productPrefixFreshS rows cols s j p.1.val p.2.val = true ↔
      ∀ i : Fin j, pre.row i ≠ p.1 ∧ pre.col i ≠ p.2 := by
  let bad (i : ℕ) := productPrefixIndexS s rows i = p.1.val ∨ productPrefixIndexS s cols i = p.2.val
  have hb : firstIdx bad j ≤ j := firstIdx_le
  change decide (firstIdx bad j = j) = true ↔ _
  rw [decide_eq_true_eq, show firstIdx bad j = j ↔ ¬ firstIdx bad j < j by omega, firstIdx_lt_iff]
  constructor
  · intro h i
    refine ⟨fun hr => h ⟨i.val, i.isLt, Or.inl ?_⟩, fun hc => h ⟨i.val, i.isLt, Or.inr ?_⟩⟩
    · rw [hRead.1 i, hr]
    · rw [hRead.2 i, hc]
  · rintro h ⟨i, hi, hbad⟩
    let k : Fin j := ⟨i, hi⟩
    change productPrefixIndexS s rows k.val = p.1.val ∨ productPrefixIndexS s cols k.val =
        p.2.val at hbad
    rw [hRead.1 k, hRead.2 k] at hbad
    exact hbad.elim (fun he => (h k).1 (Fin.ext he)) (fun he => (h k).2 (Fin.ext he))

/-- The bounded numerical test agrees with the typed test for that pair. -/
theorem productPrefixCandidateS_iff (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (F.K z))
    (TX : Fin l → Matrix (Fin hX) (Fin hX) (F.K z)) (TY : Fin r → Matrix (Fin hY) (Fin hY) (F.K z))
    (eX : Fin hX) (eY : Fin hY) (pre : OrderPrefix s j) {rows cols : List Bool}
    (hRead : pre.Readback rows cols) (p : Fin (s * s)) :
    productPrefixCandidateS F z (productAffineCode F C) (FPNormRank.subCode F z l hX TX)
      (FPNormRank.subCode F z r hY TY) rows cols (productShapeOf (l := l)
          (r := r) eX eY) s j p.val = true ↔
      fullPrefixExtension pre C TX TY eX eY (finProdFinEquiv.symm p) = true := by
  let q : Fin s × Fin s := finProdFinEquiv.symm p
  let d := productShapeOf (l := l) (r := r) eX eY
  change (productPrefixFreshS rows cols s j q.1.val q.2.val &&
      productZeroBaseFullS F z (productPrefixMinorS F z (productAffineCode F C) rows cols d
        s j q.1.val q.2.val) (FPNormRank.subCode F z l hX TX) (FPNormRank.subCode F z r hY TY) d
            (j + 1)) = true ↔ _
  rw [Bool.and_eq_true, productPrefixFreshS_iff pre hRead q,
    productPrefixMinorS_enc F C eX eY pre hRead q, productZeroBaseFullS_enc,
    fullPrefixExtension, Bool.and_eq_true, decide_eq_true_eq]

private theorem prefixPairs_ofFn (s : ℕ) :
    ((List.finRange s).flatMap fun i => (List.finRange s).map fun k => (i, k)) =
      List.ofFn (finProdFinEquiv.symm : Fin (s * s) → Fin s × Fin s) := by
  rw [List.ofFn_mul]
  change ((List.ofFn fun i : Fin s => i).map fun i => (List.ofFn fun k : Fin s => k).map fun k =>
      (i, k)).flatten = _
  simp only [List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg (List.ofFn (n := s))
  funext i
  apply congrArg (List.ofFn (n := s))
  funext k
  apply (finProdFinEquiv : Fin s × Fin s ≃ Fin (s * s)).injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (productFinIndex_val i k)

/-- The numerical search returns the same pair as the typed determinant loop. -/
theorem productPrefixSelectS_spec (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (F.K z))
    (TX : Fin l → Matrix (Fin hX) (Fin hX) (F.K z)) (TY : Fin r → Matrix (Fin hY) (Fin hY) (F.K z))
    (eX : Fin hX) (eY : Fin hY) (pre : OrderPrefix s j) {rows cols : List Bool}
    (hRead : pre.Readback rows cols) :
    let p := productPrefixSelectS F z (productAffineCode F C) (FPNormRank.subCode F z l hX TX)
      (FPNormRank.subCode F z r hY TY) rows cols (productShapeOf (l := l) (r := r) eX eY) s j
    selectFullPrefix pre C TX TY eX eY =
      if hp : p < s * s then some (finProdFinEquiv.symm ⟨p, hp⟩) else none := by
  rw [selectFullPrefix, prefixPairs_ofFn]
  exact FPNormRank.find?_ofFn_firstIdx finProdFinEquiv.symm (fullPrefixExtension pre C TX TY eX
      eY) _
    (fun i hi => productPrefixCandidateS_iff F C TX TY eX eY pre hRead ⟨i, hi⟩)

/-- The pivot vector is the canonical code of the newest coordinate vector. -/
theorem productPrefixPivotS_enc (j : ℕ) :
    productPrefixPivotS F z j = productVectorCode F (z := z) (Pi.single (Fin.last j) 1) := by
  unfold productPrefixPivotS productVectorCode FieldCode.vecEnc
  refine List.flatMap_congr fun i hi => ?_
  have hi' := List.mem_range.mp hi
  have he : (⟨i, hi'⟩ : Fin (j + 1)) = Fin.last j ↔ i = j := Fin.ext_iff
  rw [extZero, dite_eq_left hi']
  by_cases h : i = j
  · rw [ite_eq_left h, F.one_eq, he.mpr h, Pi.single_eq_same]
  · rw [ite_eq_right h, F.zero_eq, Pi.single_eq_of_ne (fun hf => h (he.mp hf))]

end Counting.FixedJoin
