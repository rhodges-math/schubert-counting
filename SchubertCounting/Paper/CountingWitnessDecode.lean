module

public import SchubertCounting.Paper.CountingWitnessVerifier

/-!
# Decoding an accepted witness (§6.4)

For an input passing the checks on the triple (`TripleChecks`), the triple `(u, v; w)` it encodes
is balanced with `u ≤ w` and `v ≤ w`, and `ℓ(w)` is the number of parameters
(`TripleChecks.dimP_eq`). A witness `η` accepted by the checks `AcceptsAt` reads as a consistent
label `readLabel η` and an integer `1 ≤ j ≤ |det 𝓔|`, and `η` is the witness string of this pair
(`eq_witnessString`).
-/

@[expose] public section

namespace Counting.Witness

open Complexity Encodings Sandwich BruhatIntervals.TypeA

variable {x η : List Bool}

namespace TripleChecks

variable (hx : TripleChecks x)
include hx

/-- The internal code of the input is valid. -/
theorem icode_valid : ValidPermutationTriple (icode x) :=
  validPermutationTriple_translation hx.valid

/-- The triple is balanced. -/
theorem balanced_length :
    (permutationCoxeterSystem (rk x)).length (perm x hx.icode_valid 2) =
      (permutationCoxeterSystem (rk x)).length (perm x hx.icode_valid 0) +
        (permutationCoxeterSystem (rk x)).length (perm x hx.icode_valid 1) := by
  have h0 : invCount x 0 = _ := invCount_eq_length hx.icode_valid 0
  have h1 : invCount x 1 = _ := invCount_eq_length hx.icode_valid 1
  have h2 : invCount x 2 = _ := invCount_eq_length hx.icode_valid 2
  have := hx.balanced
  omega

/-- `u ≤ w`. -/
theorem le_left : (permutationCoxeterSystem (rk x)).BruhatLE (perm x hx.icode_valid 0)
    (perm x hx.icode_valid 2) :=
  (bruhatTest_iff hx.icode_valid 0).1 ((rankTest_iff x 0).1 hx.rank_left)

/-- `v ≤ w`. -/
theorem le_right : (permutationCoxeterSystem (rk x)).BruhatLE (perm x hx.icode_valid 1)
    (perm x hx.icode_valid 2) :=
  (bruhatTest_iff hx.icode_valid 1).1 ((rankTest_iff x 1).1 hx.rank_right)

/-- The number of parameters is `ℓ(w)`, the dimension read by the verifier. -/
theorem dimP_eq : dimP x hx.icode_valid = dimW x := by
  have h2 : invCount x 2 = _ := invCount_eq_length hx.icode_valid 2
  rw [dimP, numParams_eq_length _ _ _ hx.balanced_length hx.le_left hx.le_right, dimW, h2]

/-- `M = N - ℓ(w)` is the number of allowed positions. -/
theorem card_allowedPos :
    Fintype.card (AllowedPos (Fin.revPerm * perm x hx.icode_valid 2)) = numCls x := by
  have h1 := Counting.card_allowedPos (Fin.revPerm * perm x hx.icode_valid 2)
  have h2 := length_rev_mul_add (perm x hx.icode_valid 2)
  have h3 := numLower_eq (rk x)
  have h4 := numPos_eq x
  have h5 : invCount x 2 = _ := invCount_eq_length hx.icode_valid 2
  rw [numCls, dimW]
  omega

/-- The shift `M + 1` of the entries. -/
theorem shift_eq : shift (rk x) (dimP x hx.icode_valid) = numCls x + 1 := by
  rw [shift, hx.dimP_eq, ← numPos_eq, numCls]

/-- **The procedure of Theorem 6.16 on the partition and the matrix**, in the form of the query of
the verifier. -/
theorem query_iff {test : Language} (hspec : DecidesConsistency test)
    {j : LowerPos (rk x) → LowerPos (rk x)} (hj1 : ∀ e, j e ≤ e) (hj2 : ∀ e, j (j e) = j e)
    (E : Matrix (Fin (dimP x hx.icode_valid)) (Fin (dimP x hx.icode_valid)) ℤ) :
    pair x (dataBits (numPos x) (ancWidth x) (dimW x * dimW x) (anchorIdx j) (rowMajor E)) ∈
        test ↔ Label.ofData j E ∈ labels x hx.icode_valid := by
  have h := hspec (rk x) (perm x hx.icode_valid 0) (perm x hx.icode_valid 1)
    (perm x hx.icode_valid 2) (rk_pos hx.icode_valid) hx.balanced_length hx.le_left
    hx.le_right j hj1 hj2 E
  have hc : labelCode j E = dataBits (numPos x) (ancWidth x) (dimW x * dimW x) (anchorIdx j)
      (rowMajor E) := by
    unfold labelCode ancWidth
    rw [numPos_eq, ← hx.dimP_eq]
  rw [← eq_tripleCode hx.icode_valid, hc] at h
  exact h.trans mem_labels.symm

end TripleChecks

/-! ### The anchors read -/

/-- The zero-based anchor index read for the `e`th position. -/
noncomputable def ancIdx (x η : List Bool) (e : ℕ) : ℕ := ancNum x η e - 1

/-- The label read from a witness: the partition of the anchor indices and the matrix `𝓔`. -/
noncomputable def readLabel (hv : ValidPermutationTriple (icode x)) (η : List Bool) :
    Label (rk x) (dimP x hv) :=
  Label.ofData (jOf (ancIdx x η)) (matOf (dimP x hv) (entVal x η))

/-- The anchor map of the label read. -/
theorem readLabel_anchor (hv : ValidPermutationTriple (icode x)) :
    (readLabel hv η).anchor = jOf (ancIdx x η) := rfl

section Read

variable (ht : TokensOK x η)
include ht

/-- The integers read are positive. -/
theorem tokVal_pos {i : ℕ} (hi : i < numTok x) : 0 < tokVal x η i := (ht.1 i hi).1

/-- An anchor index read is one more than a zero-based position index. -/
theorem ancNum_eq {e : ℕ} (he : e < numPos x) : ancNum x η e = ancIdx x η e + 1 := by
  have := tokVal_pos ht (i := e) (by unfold numTok; omega)
  unfold ancIdx ancNum
  omega

/-- The anchor indices read are positions. -/
theorem ancIdx_lt {e : ℕ} (he : e < numPos x) : ancIdx x η e < numPos x := by
  have := ht.2.1 e he
  have := ancNum_eq ht he
  omega

variable (hb : BlocksOK x η)
include hb

omit ht in
/-- The partition read has `a(e) ≤ e`. -/
theorem ancIdx_le {e : ℕ} (he : e < numPos x) : ancIdx x η e ≤ e := by
  by_contra hlt
  exact (hb.2 e he).2 e (by unfold ancIdx at hlt; omega) rfl

omit ht in
/-- The anchor of an anchor is itself. -/
theorem ancIdx_ancIdx {e : ℕ} (he : e < numPos x) : ancIdx x η (ancIdx x η e) = ancIdx x η e := by
  have := (hb.2 e he).1
  unfold ancIdx
  omega

end Read

/-- The determinant of a matrix with row-major entries, for two equal sizes. -/
theorem det_matOf_cast {d d' : ℕ} (h : d = d') (f : ℕ → ℤ) :
    (matOf d f).det = (matOf d' f).det := by
  subst h
  rfl

/-- The determinant of the matrix read at the size `ℓ(w)` of the label. -/
theorem det_readMat (hx : TripleChecks x) :
    (matOf (dimP x hx.icode_valid) (entVal x η)).det = (expMat x η).det :=
  det_matOf_cast hx.dimP_eq _

/-- The code of the label read. -/
theorem labelQuery_eq (hx : TripleChecks x) (ht : TokensOK x η) :
    labelQuery x η = dataBits (numPos x) (ancWidth x) (dimW x * dimW x)
      (anchorIdx (jOf (n := rk x) (ancIdx x η)))
      (rowMajor (matOf (dimP x hx.icode_valid) (entVal x η))) := by
  refine dataBits_congr (fun e he => ?_) (fun t htd => ?_)
  · rw [anchorIdx_jOf (fun e' he' => by rw [← numPos_eq] at he' ⊢; exact ancIdx_lt ht he')
      (by rwa [← numPos_eq])]
    rfl
  · exact (rowMajor_matOf _ (by rwa [hx.dimP_eq])).symm

/-- A witness passing the check of the encoding is the padded code of the integers read. -/
theorem eq_padTo (ht : TokensOK x η) : η = padTo η.length (positiveListCode (readNums x η)) := by
  have h := eq_of_tokensOK ht
  set r := (positiveRemainder (lastTok x η)).length
  set c := positiveListCode (readNums x η)
  have hl : η.length = c.length + r := by
    have := congrArg List.length h
    rwa [List.length_append, List.length_replicate] at this
  have hr : η.length - c.length = r := by omega
  unfold padTo
  rw [hr]
  exact h

/-! ### Accepted witnesses -/

section Accepted

variable {test : Language} {len : ℕ} (hspec : DecidesConsistency test) (hx : TripleChecks x)
  (ha : AcceptsAt test len x η)
include hspec hx ha

/-- **The label read from an accepted witness is consistent.** -/
theorem readLabel_mem : readLabel hx.icode_valid η ∈ labels x hx.icode_valid := by
  obtain ⟨-, -, ht, hb, -, hq⟩ := ha
  have hlt : ∀ e < numLower (rk x), ancIdx x η e < numLower (rk x) := fun e he => by
    rw [← numPos_eq] at he ⊢
    exact ancIdx_lt ht he
  have hj1 : ∀ p, jOf (n := rk x) (ancIdx x η) p ≤ p :=
    (jOf_le_iff hlt).2 fun e he => ancIdx_le hb (by rwa [numPos_eq])
  have hj2 : ∀ p, jOf (n := rk x) (ancIdx x η) (jOf (ancIdx x η) p) = jOf (ancIdx x η) p :=
    (jOf_jOf_iff hlt).2 fun e he => ancIdx_ancIdx hb (by rwa [numPos_eq])
  rw [labelQuery_eq hx ht] at hq
  exact (hx.query_iff hspec hj1 hj2 _).1 hq

/-- The matrix `𝓔` of the label read is the matrix read. -/
theorem exponentMatrix_readLabel :
    (readLabel hx.icode_valid η).exponentMatrix = matOf (dimP x hx.icode_valid) (entVal x η) := by
  have hc := (isLabel_of_mem_labels (readLabel_mem hspec hx ha)).card_nonAnchor
  rw [card_nonAnchor_eq, readLabel_anchor] at hc
  rw [readLabel]
  exact exponentMatrix_ofData _ _ hc

/-- **The final integer read is at most the weight**: `1 ≤ j ≤ |det 𝓔|`. -/
theorem jNum_mem_Icc : jNum x η ∈ Finset.Icc 1 (readLabel hx.icode_valid η).weight := by
  have hE := exponentMatrix_readLabel hspec hx ha
  obtain ⟨-, -, -, -, hi, -⟩ := ha
  rw [Finset.mem_Icc, Label.weight, hE, det_readMat hx]
  have h1 := hi.2.1
  have h2 := hi.2.2
  rw [← Int.natCast_natAbs] at h2
  constructor <;> omega

/-- The integers read are the integers of the label read and `j`. -/
theorem readNums_eq : readNums x η = labelNums (readLabel hx.icode_valid η) (jNum x η) := by
  have hE := exponentMatrix_readLabel hspec hx ha
  obtain ⟨-, -, ht, -, -, -⟩ := ha
  have hlt : ∀ e < numLower (rk x), ancIdx x η e < numLower (rk x) := fun e he => by
    rw [← numPos_eq] at he ⊢
    exact ancIdx_lt ht he
  have h1 : (List.range (numPos x)).map (tokVal x η) = (List.range (numLower (rk x))).map
      (fun e => anchorIdx (readLabel hx.icode_valid η).anchor e + 1) := by
    rw [← numPos_eq]
    refine List.map_congr_left fun e he => ?_
    have he := List.mem_range.1 he
    change _ = anchorIdx (jOf (ancIdx x η)) e + 1
    rw [anchorIdx_jOf hlt (by rwa [← numPos_eq])]
    exact ancNum_eq ht he
  have hdd : dimP x hx.icode_valid * dimP x hx.icode_valid = dimW x * dimW x := by
    rw [hx.dimP_eq]
  have h2 : (List.range (dimW x * dimW x)).map (fun t => tokVal x η (numPos x + t)) =
      (List.range (dimP x hx.icode_valid * dimP x hx.icode_valid)).map (fun t =>
        (rowMajor (readLabel hx.icode_valid η).exponentMatrix t +
          shift (rk x) (dimP x hx.icode_valid)).toNat) := by
    rw [hE, hx.shift_eq, hdd]
    refine List.map_congr_left fun t htd => ?_
    rw [rowMajor_matOf _ (by rw [hdd]; exact List.mem_range.1 htd)]
    rw [entVal, entNum, sub_add_cancel, Int.toNat_natCast]
  simp only [readNums, numTok, List.range_add, List.map_append, List.map_map,
    Function.comp_def]
  rw [h1, h2, labelNums]

/-- **An accepted witness is the witness string of the label read and `j`.** -/
theorem eq_witnessString :
    η = witnessString len (readLabel hx.icode_valid η) (jNum x η) := by
  have hr := readNums_eq hspec hx ha
  obtain ⟨-, hl, ht, -⟩ := ha
  have := eq_padTo ht
  rw [hl, hr] at this
  exact this

end Accepted

end Counting.Witness
