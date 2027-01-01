module

public import SchubertCounting.Paper.CountingMembershipVerifier
public import SchubertCounting.SchubertHardness.SchubertInput
public import SchubertCounting.Encodings.PermutationCodeFP

/-!
# Polynomial-time reading of inputs and witnesses (§6.4)

The quantities read by the verifier of §6.4 are polynomial-time: the rank, the entries and the
inversion counts of the input ("inversion counting ... polynomial-time tests"), the prefix
counts of the rank criterion, and the fields of a witness. Every statement is for an input
`X z` and a witness `Y z` given by polynomial-time functions of a context `z`.
-/

@[expose] public section

namespace Counting

open Complexity Encodings Sandwich LinearProgramming

variable {X Y : List Bool → List Bool} {I J K : List Bool → ℕ}

/-- The internal code is polynomial-time. -/
theorem icode_mem_FP : icode ∈ FP := paperTripleToInternal_mem_FP

/-- The internal code of a polynomial-time input. -/
theorem icode_comp (hX : X ∈ FP) : (fun z => icode (X z)) ∈ FP :=
  mem_FP_comp hX icode_mem_FP

/-- The rank is polynomial-time. -/
theorem rk_unary (hX : X ∈ FP) : UnaryFn fun z => rk (X z) :=
  tripleListLength_unary (icode_comp hX) (UnaryFn.const 0)

/-- The entries are polynomial-time. -/
theorem ent_unary (hX : X ∈ FP) (hK : UnaryFn K) (hI : UnaryFn I) :
    UnaryFn fun z => ent (X z) (K z) (I z) :=
  boundedTripleEntry_unary (icode_comp hX) (rk_unary hX) hK hI

/-- The inversion counts are polynomial-time. -/
theorem invCount_unary (hX : X ∈ FP) (hK : UnaryFn K) : UnaryFn fun z => invCount (X z) (K z) :=
  (boundedTripleInversionCount_unary false (icode_comp hX) (rk_unary hX) hK).of_eq fun z => by
    simp only [boundedTripleInversionCount, invCount, boundedVectorEntry,
      Bool.false_eq_true, ↓reduceIte]
    rfl

/-- `N` is polynomial-time. -/
theorem numPos_unary (hX : X ∈ FP) : UnaryFn fun z => numPos (X z) :=
  ((rk_unary hX).mul ((rk_unary hX).add (UnaryFn.const 1))).div (UnaryFn.const 2)

/-- `ℓ(w)` is polynomial-time. -/
theorem dimW_unary (hX : X ∈ FP) : UnaryFn fun z => dimW (X z) :=
  invCount_unary hX (UnaryFn.const 2)

/-- `m` is polynomial-time. -/
theorem numCls_unary (hX : X ∈ FP) : UnaryFn fun z => numCls (X z) :=
  (numPos_unary hX).sub (dimW_unary hX)

/-- The width of `h` is polynomial-time. -/
theorem hWidth_unary (hX : X ∈ FP) : UnaryFn fun z => hWidth (X z) :=
  (dimW_unary hX).mul ((dimW_unary hX).mul (numCls_unary hX)).size

/-- The anchor width is polynomial-time. -/
theorem ancWidth_unary (hX : X ∈ FP) : UnaryFn fun z => ancWidth (X z) :=
  (numPos_unary hX).size

/-- The witness length is polynomial-time. -/
theorem witnessLength_unary : UnaryFn witnessLength := by
  have hX : (id : List Bool → List Bool) ∈ FP := id_mem_FP
  have hB := (numCls_unary hX).size.add (UnaryFn.const 1)
  exact (((hWidth_unary hX).add hB).add ((numPos_unary hX).mul (ancWidth_unary hX))).add
    (((dimW_unary hX).mul (dimW_unary hX)).mul hB)

/-- The prefix counts of the rank criterion are polynomial-time. -/
theorem prefixCount_unary (hX : X ∈ FP) (hK : UnaryFn K) (hI : UnaryFn I) (hJ : UnaryFn J) :
    UnaryFn fun z => prefixCount (X z) (K z) (I z) (J z) := by
  have hX1 := mem_FP_comp pairFst_mem_FP hX
  have hp := FPPred.lt (ent_unary hX1 (hK.comp pairFst_mem_FP) UnaryFn.idx)
    (hJ.comp pairFst_mem_FP)
  refine (hI.count hp).of_eq fun z => ?_
  simp only [prefixCount, Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- **The rank criterion is a polynomial-time test** (§2.1). -/
theorem bruhatTest_fpPred (hX : X ∈ FP) (hK : UnaryFn K) :
    FPPred fun z => BruhatTest (X z) (K z) := by
  have hX1 := mem_FP_comp pairFst_mem_FP hX
  have hX2 := mem_FP_comp pairFst_mem_FP hX1
  have hK2 := (hK.comp pairFst_mem_FP).comp pairFst_mem_FP
  have hP := UnaryFn.idx.comp pairFst_mem_FP
  have hle := FPPred.le (prefixCount_unary hX2 (UnaryFn.const 2) hP UnaryFn.idx)
    (prefixCount_unary hX2 hK2 hP UnaryFn.idx)
  have hin := FPPred.forall_lt ((rk_unary hX1).add (UnaryFn.const 1)) hle
  refine (FPPred.forall_lt ((rk_unary hX).add (UnaryFn.const 1)) hin).of_iff fun z => ?_
  simp only [BruhatTest, Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

/-! ### Fields of the witness -/

/-- The width `B` is polynomial-time. -/
theorem widthRead_unary (hX : X ∈ FP) (hY : Y ∈ FP) :
    UnaryFn fun z => widthRead (X z) (Y z) :=
  UnaryFn.leadingTrueLength (drop_mem_FP hY (hWidth_unary hX))

/-- The start of the data is polynomial-time. -/
theorem dataStart_unary (hX : X ∈ FP) (hY : Y ∈ FP) :
    UnaryFn fun z => dataStart (X z) (Y z) :=
  ((hWidth_unary hX).add (widthRead_unary hX hY)).add (UnaryFn.const 1)

/-- The anchor indices are polynomial-time. -/
theorem ancRead_unary (hX : X ∈ FP) (hY : Y ∈ FP) (hI : UnaryFn I) :
    UnaryFn fun z => ancRead (X z) (Y z) (I z) :=
  UnaryFn.fromBitsLE_min (blockOf_mem_FP (ancWidth_unary hX)
    (drop_mem_FP hY (dataStart_unary hX hY)) hI) (numPos_unary hX)

/-- The start of the entries is polynomial-time. -/
theorem entStart_unary (hX : X ∈ FP) (hY : Y ∈ FP) :
    UnaryFn fun z => entStart (X z) (Y z) :=
  (dataStart_unary hX hY).add ((numPos_unary hX).mul (ancWidth_unary hX))

/-- The entry fields are polynomial-time. -/
theorem fieldRead_mem_FP (hX : X ∈ FP) (hY : Y ∈ FP) (hI : UnaryFn I) :
    (fun z => fieldRead (X z) (Y z) (I z)) ∈ FP :=
  blockOf_mem_FP ((widthRead_unary hX hY).add (UnaryFn.const 1))
    (drop_mem_FP hY (entStart_unary hX hY)) hI

/-- The sign bits are polynomial-time. -/
theorem signRead_fpPred (hX : X ∈ FP) (hY : Y ∈ FP) (hI : UnaryFn I) :
    FPPred fun z => signRead (X z) (Y z) (I z) = true :=
  (FPPred.getBit (fieldRead_mem_FP hX hY hI) (UnaryFn.const 0)).of_iff fun z => by
    unfold signRead
    cases fieldRead (X z) (Y z) (I z) <;> rfl

/-- The magnitudes are polynomial-time. -/
theorem magRead_unary (hX : X ∈ FP) (hY : Y ∈ FP) (hI : UnaryFn I) :
    UnaryFn fun z => magRead (X z) (Y z) (I z) :=
  (UnaryFn.fromBitsLE_min (drop_mem_FP (fieldRead_mem_FP hX hY hI) (UnaryFn.const 1))
    ((numCls_unary hX).add (UnaryFn.const 1))).of_eq fun z => by
      simp only [magRead, List.drop_one]

/-- The entries are polynomial-time words at every polynomial-time width. -/
theorem entRead_wordFn {W : List Bool → ℕ} (hW : UnaryFn W) (hX : X ∈ FP) (hY : Y ∈ FP)
    (hI : UnaryFn I) : WordFn W fun z => entRead (X z) (Y z) (I z) := by
  have hm := WordFn.ofNat hW (magRead_unary hX hY hI)
  classical
  exact (WordFn.ite (signRead_fpPred hX hY hI) hm.neg hm).of_eq fun z => by
    simp only [entRead]

/-- The integer `h` is a polynomial-time word at every polynomial-time width `W ≥ H`. -/
theorem hRead_wordFn {W : List Bool → ℕ} (hW : UnaryFn W) (hX : X ∈ FP) (hY : Y ∈ FP)
    (hle : ∀ z, hWidth (X z) ≤ W z) : WordFn W fun z => (hRead (X z) (Y z) : ℤ) := by
  have h := fitTo_mem_FP hW (take_mem_FP hY (hWidth_unary hX))
  refine mem_FP_of_eq h fun z => ?_
  rw [fitTo_unsigned_word _ _ ((List.length_take_le _ _).trans (hle z)),
    Complexity.binValLE_eq_fromBitsLE]
  rfl

end Counting
