module

public import SchubertCounting.Paper.CountingWitnessVerifier
public import SchubertCounting.Paper.CountingMembershipFP
public import SchubertCounting.Encodings.NaturalBinaryOutput

/-!
# The checks of the verifier of §6.4 are polynomial-time

The verifier checks that the input encodes a permutation triple, checks balance by counting
inversions and tests `u ≤ w` and `v ≤ w` by (2.2), on the encoding of [HY26] computed in
polynomial time (`Counting.rankCode_mem_FP`). It then checks the encoding of the witness,
including the padding, and the partition into `M` blocks. Each of these checks is a
polynomial-time test (`tripleChecks_fpPred`, `tokensOK_fpPred`, `blocksOK_fpPred`). Every
statement is for an input `X z` and a witness `Y z` given by polynomial-time functions of a
context `z`.
-/

@[expose] public section

namespace Counting.Witness

open Complexity Encodings Sandwich LinearProgramming

variable {X Y : List Bool → List Bool} {I : List Bool → ℕ}

/-- **The checks on the triple are polynomial-time.** -/
theorem tripleChecks_fpPred (hX : X ∈ FP) : FPPred fun z => TripleChecks (X z) := by
  have hvalid := paperTripleValid_fpPred.comp hX
  have hbal := FPPred.eq (invCount_unary hX (UnaryFn.const 2))
    ((invCount_unary hX (UnaryFn.const 0)).add (invCount_unary hX (UnaryFn.const 1)))
  have hr : ∀ k : ℕ, FPPred fun z => RankTest (X z) k := fun k =>
    (bruhatTest_fpPred hX (UnaryFn.const k)).of_iff fun z => (rankTest_iff _ _).symm
  exact (hvalid.and (hbal.and ((hr 0).and (hr 1)))).of_iff fun z =>
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-- The witness length is polynomial-time. -/
theorem witLen_unary (hX : X ∈ FP) : UnaryFn fun z => witLen (X z) :=
  (UnaryFn.const 3).mul (((UnaryFn.length hX).add (UnaryFn.const 1)).pow_const 10)

/-- The number of integers before `j` is polynomial-time. -/
theorem numTok_unary (hX : X ∈ FP) : UnaryFn fun z => numTok (X z) :=
  (numPos_unary hX).add ((dimW_unary hX).mul (dimW_unary hX))

/-- The reading bound is polynomial-time. -/
theorem cap_unary (hX : X ∈ FP) : UnaryFn fun z => cap (X z) :=
  ((numPos_unary hX).add ((UnaryFn.const 2).mul (numCls_unary hX))).add (UnaryFn.const 1)

/-- The integers read are polynomial-time. -/
theorem tokVal_unary (hX : X ∈ FP) (hY : Y ∈ FP) (hI : UnaryFn I) :
    UnaryFn fun z => tokVal (X z) (Y z) (I z) :=
  positiveValueBound_unary (cap_unary hX) (tokenTail_mem_FP hY hI)

/-- The anchor indices read are polynomial-time. -/
theorem ancNum_unary (hX : X ∈ FP) (hY : Y ∈ FP) (hI : UnaryFn I) :
    UnaryFn fun z => ancNum (X z) (Y z) (I z) :=
  tokVal_unary hX hY hI

/-- The code of `j` and the padding are polynomial-time. -/
theorem lastTok_mem_FP (hX : X ∈ FP) (hY : Y ∈ FP) : (fun z => lastTok (X z) (Y z)) ∈ FP :=
  tokenTail_mem_FP hY (numTok_unary hX)

/-- The digits of `j`, least significant first. -/
theorem jDigits_mem_FP (hX : X ∈ FP) (hY : Y ∈ FP) :
    (fun z => (positiveDigits (lastTok (X z) (Y z))).reverse) ∈ FP := by
  have h := mem_FP_comp (positiveDigits_mem_FP (lastTok_mem_FP hX hY)) reverse_mem_FP
  rw [Function.comp_def] at h
  exact h

/-- The canonical binary digits of `j` are polynomial-time. -/
theorem jNum_bits_mem_FP (hX : X ∈ FP) (hY : Y ∈ FP) :
    (fun z => (jNum (X z) (Y z)).bits) ∈ FP :=
  mem_FP_of_eq (binaryValue_bits_mem_FP (jDigits_mem_FP hX hY)) fun z => by
    rw [LinearProgramming.binValLE_eq_fromBitsLE]
    rfl

/-- The code of an integer from its canonical binary digits. -/
theorem positiveIntCode_mem_FP_of_bits {V : List Bool → ℕ} (hb : (fun z => (V z).bits) ∈ FP) :
    (fun z => positiveIntCode (V z)) ∈ FP :=
  Cobham.appendFn_mem_FP ((UnaryFn.length hb).replicate_mem_FP true)
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) (mem_FP_comp hb reverse_mem_FP))

/-- A natural number is positive exactly when it has a binary digit. -/
theorem pos_iff_bits (v : ℕ) : 0 < v ↔ 0 < v.bits.length := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos v.bits.length with h0 | h0
    · rw [← Nat.fromBitsLE_bits v, List.eq_nil_of_length_eq_zero h0] at h
      simp [Nat.fromBitsLE, Nat.fromBits] at h
    · exact h0
  · intro h
    rcases Nat.eq_zero_or_pos v with rfl | h0
    · simp at h
    · exact h0

/-- **The check of the encoding is polynomial-time.** -/
theorem tokensOK_fpPred (hX : X ∈ FP) (hY : Y ∈ FP) : FPPred fun z => TokensOK (X z) (Y z) := by
  have hX1 : (fun w => X (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hX
  have hY1 : (fun w => Y (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hY
  have h1 := FPPred.forall_lt (numTok_unary hX)
    (positiveToken_fpPred (cap_unary hX1) (tokenTail_mem_FP hY1 UnaryFn.idx))
  have h2 := FPPred.forall_lt (numPos_unary hX)
    (FPPred.le (tokVal_unary hX1 hY1 UnaryFn.idx) (numPos_unary hX1))
  have h3 := FPPred.forall_lt ((dimW_unary hX).mul (dimW_unary hX))
    (FPPred.le (tokVal_unary hX1 hY1 ((numPos_unary hX1).add UnaryFn.idx))
      (((UnaryFn.const 2).mul (numCls_unary hX1)).add (UnaryFn.const 1)))
  have hbits := jNum_bits_mem_FP hX hY
  have h4 := (FPPred.lt (UnaryFn.const 0) (UnaryFn.length hbits)).of_iff fun z =>
    (pos_iff_bits (jNum (X z) (Y z))).symm
  have hL := lastTok_mem_FP hX hY
  have hR := positiveRemainder_mem_FP hL
  have h5 := FPPred.eqString hL
    (Cobham.appendFn_mem_FP (positiveIntCode_mem_FP_of_bits hbits) hR)
  have h6 := FPPred.eqString hR ((UnaryFn.length hR).replicate_mem_FP false)
  refine (h1.and (h2.and (h3.and (h4.and (h5.and h6))))).of_iff fun z => ?_
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate, TokensOK, tokVal, ancNum,
    entNum, numTok]

/-- **The check of the partition is polynomial-time.** -/
theorem blocksOK_fpPred (hX : X ∈ FP) (hY : Y ∈ FP) : FPPred fun z => BlocksOK (X z) (Y z) := by
  have hX1 : (fun w => X (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hX
  have hY1 : (fun w => Y (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hY
  have hX2 := mem_FP_comp pairFst_mem_FP hX1
  have hY2 := mem_FP_comp pairFst_mem_FP hY1
  have hI1 : UnaryFn fun w => (pairSnd (pairFst w)).length := UnaryFn.idx.comp pairFst_mem_FP
  -- the number of blocks
  have hex := FPPred.exists_lt (numPos_unary hX1)
    (FPPred.eq (ancNum_unary hX2 hY2 UnaryFn.idx) (hI1.add (UnaryFn.const 1)))
  have hcount := FPPred.eq ((numPos_unary hX).count hex) (numCls_unary hX)
  -- the anchors are the first positions of their blocks
  have ha1 := ancNum_unary hX1 hY1 UnaryFn.idx
  have hfix := FPPred.eq (ancNum_unary hX1 hY1 (ha1.sub (UnaryFn.const 1))) ha1
  have hmin := FPPred.forall_lt (ha1.sub (UnaryFn.const 1))
    (FPPred.eq (ancNum_unary hX2 hY2 UnaryFn.idx) (ancNum_unary hX2 hY2 hI1)).not
  have hall := FPPred.forall_lt (numPos_unary hX) (hfix.and hmin)
  refine (hcount.and hall).of_iff fun z => ?_
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate, BlocksOK, numBlocks,
    Function.comp_apply, ne_eq]

end Counting.Witness
