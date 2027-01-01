module

public import SchubertCounting.Paper.CountingWitnessDecode

/-!
# Encoding a consistent label (§6.4)

For an encoding of [HY26] passing the checks on the triple, every consistent label `L` and every
integer `1 ≤ j ≤ |det 𝓔|` give a witness string of any fixed length `len ≥ 3 (n + 1)^10`
(`length_witnessString`) which passes the checks `AcceptsAt` (`accepts_witnessString`). With
`eq_witnessString`, the accepted witnesses are exactly the witness strings of these pairs
(`acceptsAt_iff`).
-/

@[expose] public section

namespace Counting.Witness

open Complexity Encodings Sandwich

variable {n d : ℕ}

/-- The integers of a pair, position by position: anchor indices first. -/
theorem labelNums_getElem_anc (L : Label n d) (j : ℕ) {e : ℕ} (he : e < numLower n) :
    (labelNums L j)[e]'(by rw [length_labelNums]; omega) = anchorIdx L.anchor e + 1 := by
  simp only [labelNums, List.getElem_append]
  simp only [List.length_append, List.length_map, List.length_range]
  rw [dite_eq_left (by omega), dite_eq_left he]
  simp

/-- The integers of a pair: then the shifted entries of `𝓔`. -/
theorem labelNums_getElem_ent (L : Label n d) (j : ℕ) {t : ℕ} (ht : t < d * d) :
    (labelNums L j)[numLower n + t]'(by rw [length_labelNums]; omega) =
      (rowMajor L.exponentMatrix t + shift n d).toNat := by
  simp only [labelNums, List.getElem_append]
  simp [ht]

/-- The integers of a pair end with `j`. -/
theorem drop_labelNums (L : Label n d) (j : ℕ) :
    (labelNums L j).drop (numLower n + d * d) = [j] := by
  simp [labelNums, List.drop_append]

/-- The integers read from a padded code of integers. -/
theorem tokenTail_listCode_getD (l : List ℕ) (r : ℕ) {i : ℕ} (hi : i < l.length) :
    tokenTail (positiveListCode l ++ List.replicate r false) i =
      positiveIntCode (l.getD i 0) ++
        (positiveListCode (l.drop (i + 1)) ++ List.replicate r false) := by
  rw [tokenTail_listCode l r hi, List.getD_eq_getElem _ _ hi]

variable {test : Language} {x : List Bool}

/-- A length `len ≥ 3 (n + 1)^10` bounds the code of every pair `(L, j)` of a consistent
label. -/
theorem length_labelBits_le_len (hx : TripleChecks x) {len : ℕ}
    (hlen : 3 * (rk x + 1) ^ 10 ≤ len)
    {L : Label (rk x) (dimP x hx.icode_valid)} (hmem : L ∈ labels x hx.icode_valid)
    {j : ℕ} (hj : j ≤ L.weight) : (labelBits L j).length ≤ len := by
  have h1 := length_labelBits_le (isLabel_of_mem_labels hmem) hj
  have h2 : numLower (rk x) + 1 ≤ (rk x + 1) ^ 2 := by
    have e1 : numLower (rk x) = rk x * (rk x + 1) / 2 := by rw [← numPos_eq]; rfl
    have e3 : rk x * (rk x + 1) / 2 ≤ rk x * (rk x + 1) := Nat.div_le_self _ _
    nlinarith
  calc (labelBits L j).length ≤ 3 * (numLower (rk x) + 1) ^ 5 := h1
    _ ≤ 3 * ((rk x + 1) ^ 2) ^ 5 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h2 5)
    _ = 3 * (rk x + 1) ^ 10 := by rw [← pow_mul]
    _ ≤ len := hlen

section Encode

variable (hspec : DecidesConsistency test) (hx : TripleChecks x) {len : ℕ}
  (hlen : 3 * (rk x + 1) ^ 10 ≤ len)
  {L : Label (rk x) (dimP x hx.icode_valid)} (hmem : L ∈ labels x hx.icode_valid)
  {j : ℕ} (hj : j ∈ Finset.Icc 1 L.weight)

include hx hlen hmem hj

/-- **The witness string of a pair has the length `len`.** -/
theorem length_witnessString : (witnessString len L j).length = len := by
  have := length_labelBits_le_len hx hlen hmem (Finset.mem_Icc.1 hj).2
  simp only [witnessString, padTo, List.length_append, List.length_replicate]
  omega

include hspec in
/-- **The witness string of every pair passes the checks of the verifier.** -/
theorem accepts_witnessString : AcceptsAt test len x (witnessString len L j) := by
  have hL := isLabel_of_mem_labels hmem
  have hj1 := (Finset.mem_Icc.1 hj).1
  have hj2 := (Finset.mem_Icc.1 hj).2
  set η := witnessString len L j with hη
  set r := len - (labelBits L j).length
  have hηc : η = positiveListCode (labelNums L j) ++ List.replicate r false := rfl
  have hN := numPos_eq x
  have hd := hx.dimP_eq
  have hM := card_allowed_eq hL
  rw [hx.card_allowedPos] at hM
  have hnt : numTok x = numLower (rk x) + dimP x hx.icode_valid * dimP x hx.icode_valid := by
    rw [numTok, hN, hd]
  have hnl : (labelNums L j).length = numTok x + 1 := by rw [length_labelNums, hnt]
  -- the integers and their bounds
  have hanc : ∀ e < numPos x, (labelNums L j).getD e 0 = anchorIdx L.anchor e + 1 :=
    fun e he => by
      rw [List.getD_eq_getElem _ _ (by omega), labelNums_getElem_anc L j (by omega)]
  have hent : ∀ t < dimW x * dimW x, (labelNums L j).getD (numPos x + t) 0 =
      (rowMajor L.exponentMatrix t + shift (rk x) (dimP x hx.icode_valid)).toNat :=
    fun t ht => by
      have ht' : t < dimP x hx.icode_valid * dimP x hx.icode_valid := by rwa [hd]
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp only [hN]
      exact labelNums_getElem_ent L j ht'
  have hval : ∀ i < numTok x, 0 < (labelNums L j).getD i 0 ∧
      (labelNums L j).getD i 0 ≤ cap x ∧
        (i < numPos x → (labelNums L j).getD i 0 ≤ numPos x) ∧
        (numPos x ≤ i → (labelNums L j).getD i 0 ≤ 2 * numCls x + 1) := by
    intro i hi
    by_cases hiN : i < numPos x
    · rw [hanc i hiN]
      have := anchorIdx_lt L.anchor (n := rk x) (e := i) (by omega)
      unfold cap
      exact ⟨by omega, by omega, fun _ => by omega, fun h' => by omega⟩
    · obtain ⟨t, rfl⟩ : ∃ t, i = numPos x + t := ⟨i - numPos x, by omega⟩
      have ht : t < dimW x * dimW x := by unfold numTok at hi; omega
      rw [hent t ht]
      have := shifted_entry hL t
      rw [hx.shift_eq] at this ⊢
      unfold cap
      exact ⟨by omega, by omega, fun h' => by omega, fun _ => by omega⟩
  have htok : ∀ i < numTok x, tokVal x η i = (labelNums L j).getD i 0 := by
    intro i hi
    rw [tokVal, hηc, tokenTail_listCode_getD _ _ (by omega), positiveValueBound_code_append,
      min_eq_left (hval i hi).2.1]
  have hlast : lastTok x η = positiveIntCode j ++ List.replicate r false := by
    rw [lastTok, hηc, tokenTail_positiveListCode _ _ _ (by omega), hnt, drop_labelNums]
    simp [positiveListCode]
  have hnum : jNum x η = j := by
    rw [jNum, hlast, positiveDigits_code_append, List.reverse_reverse, Nat.fromBitsLE_bits]
  have hrem : positiveRemainder (lastTok x η) = List.replicate r false := by
    rw [hlast, positiveRemainder_code_append]
  have hancNum : ∀ e < numPos x, ancNum x η e = anchorIdx L.anchor e + 1 := fun e he => by
    rw [ancNum, htok e (by unfold numTok; omega), hanc e he]
  have hentVal : ∀ t < dimW x * dimW x, entVal x η t = rowMajor L.exponentMatrix t :=
    fun t ht => by
      have h1 := (shifted_entry hL t).1
      rw [entVal, entNum, htok _ (by unfold numTok; omega), hent t ht, Int.toNat_of_nonneg h1.le,
        hx.shift_eq]
      push_cast
      ring
  -- the check of the encoding
  have hT : TokensOK x η := by
    refine ⟨fun i hi => ?_, fun e he => ?_, fun t ht => ?_, ?_, ?_, ?_⟩
    · rw [hηc, tokenTail_listCode_getD _ _ (by omega)]
      exact positiveToken_code_append (hval i hi).1 (hval i hi).2.1 _
    · rw [ancNum, htok e (by unfold numTok; omega)]
      exact (hval e (by unfold numTok; omega)).2.2.1 he
    · rw [entNum, htok _ (by unfold numTok; omega)]
      exact (hval _ (by unfold numTok; omega)).2.2.2 (by omega)
    · rw [hnum]
      omega
    · rw [hnum, hrem, hlast]
    · rw [hrem, List.length_replicate]
  -- the check of the partition
  have hbd : ∀ e < numLower (rk x), anchorIdx L.anchor e < numLower (rk x) :=
    fun e he => anchorIdx_lt _ he
  have hjL : jOf (anchorIdx L.anchor) = L.anchor := jOf_anchorIdx L.anchor
  have hle : ∀ e < numLower (rk x), anchorIdx L.anchor e ≤ e :=
    (jOf_le_iff hbd).1 (by rw [hjL]; exact hL.anchor_le)
  have hjj : ∀ e < numLower (rk x), anchorIdx L.anchor (anchorIdx L.anchor e) =
      anchorIdx L.anchor e := (jOf_jOf_iff hbd).1 (by rw [hjL]; exact hL.anchor_anchor)
  have hB : BlocksOK x η := by
    refine ⟨?_, fun e he => ?_⟩
    · have hf : ((Finset.range (numPos x)).filter fun a =>
          ∃ e < numPos x, ancNum x η e = a + 1) =
          (Finset.range (numLower (rk x))).filter fun a => anchorIdx L.anchor a = a := by
        rw [← hN]
        refine Finset.filter_congr fun a ha => ?_
        have ha := Finset.mem_range.1 ha
        constructor
        · rintro ⟨e, he, hea⟩
          rw [hancNum e he] at hea
          have := hjj e (by omega)
          rw [← Nat.add_right_cancel hea]
          exact this
        · intro hfix
          exact ⟨a, ha, by rw [hancNum a ha, hfix]⟩
      have hc : Fintype.card {p : LowerPos (rk x) // jOf (anchorIdx L.anchor) p = p} =
          Fintype.card L.Anchor :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun p => by rw [hjL])
      rw [numBlocks, hf, ← card_fixed_jOf hbd, hc, hL.card_anchor, hx.card_allowedPos]
    · have he' : e < numLower (rk x) := by omega
      have hae := hbd e he'
      rw [hancNum e he, Nat.add_sub_cancel, hancNum _ (by omega), hjj e he']
      refine ⟨rfl, fun i hi heq => ?_⟩
      rw [hancNum i (by omega)] at heq
      have := hle i (by omega)
      omega
  -- the check of the index
  have hdet : (expMat x η).det = L.exponentMatrix.det := by
    rw [← det_readMat hx, matOf_congr (d := dimP x hx.icode_valid)
      (entv' := rowMajor L.exponentMatrix) fun t ht => hentVal t (by rwa [← hd]),
      matOf_rowMajor]
  have hI : IndexOK x η := by
    have hj' : (j : ℤ) ≤ |L.exponentMatrix.det| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hj2
    refine ⟨by rw [hdet]; exact hL.det_ne, ?_, ?_⟩
    · rw [hnum]
      exact_mod_cast hj1
    · rw [hnum, hdet]
      exact hj'
  -- the query
  have hQ : pair x (labelQuery x η) ∈ test := by
    have hq : labelQuery x η = dataBits (numPos x) (ancWidth x) (dimW x * dimW x)
        (anchorIdx L.anchor) (rowMajor L.exponentMatrix) :=
      dataBits_congr (fun e he => by rw [hancNum e he, Nat.add_sub_cancel]) hentVal
    rw [hq]
    refine (hx.query_iff hspec hL.anchor_le hL.anchor_anchor L.exponentMatrix).2 ?_
    rw [ofData_eq hL]
    exact hmem
  exact ⟨hx, length_witnessString hx hlen hmem hj, hT, hB, hI, hQ⟩

end Encode

end Counting.Witness
