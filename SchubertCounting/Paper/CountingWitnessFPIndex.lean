module

public import SchubertCounting.Paper.CountingWitnessFP
public import SchubertCounting.Paper.CountingMembershipFPCheck

/-!
# The verifier of §6.4 runs in polynomial time

The verifier checks that `𝓔` is nonsingular with entries in `[-M, M]`, checks
`1 ≤ j ≤ |det 𝓔|` and tests consistency by Theorem 6.16, all in deterministic polynomial time.
The determinant is computed exactly by fraction-free elimination on the Gram matrix, which gives
`det(𝓔)²` (`LinearProgramming.safeInverseDen_wordFn`), so `j ≤ |det 𝓔|` is tested as
`(j - 1)² < det(𝓔)²` (`indexOK_fpPred`); the partition and the matrix are written in the code
of Theorem 6.16 in polynomial time (`labelQuery_mem_FP`). Hence the verifier is in `P` when the
procedure of Theorem 6.16 is (`verifier_mem_P`).
-/

@[expose] public section

namespace Counting.Witness

open Complexity Encodings Sandwich LinearProgramming RelativizedClasses

variable {X Y : List Bool → List Bool} {I : List Bool → ℕ}

/-- The shifted entries read are polynomial-time. -/
theorem entNum_unary (hX : X ∈ FP) (hY : Y ∈ FP) (hI : UnaryFn I) :
    UnaryFn fun z => entNum (X z) (Y z) (I z) :=
  tokVal_unary hX hY ((numPos_unary hX).add hI)

/-- The absolute value of an entry read. -/
theorem natAbs_entVal (x η : List Bool) (t : ℕ) :
    (entVal x η t).natAbs = (entNum x η t - (numCls x + 1)) + (numCls x + 1 - entNum x η t) := by
  unfold entVal
  omega

/-- The absolute values of the entries read are polynomial-time. -/
theorem natAbs_entVal_unary (hX : X ∈ FP) (hY : Y ∈ FP) (hI : UnaryFn I) :
    UnaryFn fun z => (entVal (X z) (Y z) (I z)).natAbs := by
  have he := entNum_unary hX hY hI
  have hm := (numCls_unary hX).add (UnaryFn.const 1)
  exact ((he.sub hm).add (hm.sub he)).of_eq fun z => (natAbs_entVal _ _ _).symm

/-- The signs of the entries read are polynomial-time. -/
theorem entVal_neg_fpPred (hX : X ∈ FP) (hY : Y ∈ FP) (hI : UnaryFn I) :
    FPPred fun z => entVal (X z) (Y z) (I z) < 0 :=
  (FPPred.lt (entNum_unary hX hY hI) ((numCls_unary hX).add (UnaryFn.const 1))).of_iff
    fun z => by unfold entVal; omega

/-- The entries read are polynomial-time words at every polynomial-time width. -/
theorem entVal_wordFn {W : List Bool → ℕ} (hW : UnaryFn W) (hX : X ∈ FP) (hY : Y ∈ FP)
    (hI : UnaryFn I) : WordFn W fun z => entVal (X z) (Y z) (I z) :=
  ((WordFn.ofNat hW (entNum_unary hX hY hI)).sub
    (WordFn.ofNat hW ((numCls_unary hX).add (UnaryFn.const 1)))).of_eq fun _ => rfl

/-- The common width of the entries read is polynomial-time. -/
theorem entryWidth_unary (hX : X ∈ FP) (hY : Y ∈ FP) :
    UnaryFn fun z => entryWidth (dimW (X z) * dimW (X z)) (entVal (X z) (Y z)) := by
  have hX1 : (fun w => X (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hX
  have hY1 : (fun w => Y (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hY
  refine (UnaryFn.bmax ((dimW_unary hX).mul (dimW_unary hX))
    (natAbs_entVal_unary hX1 hY1 UnaryFn.idx).size).of_eq fun z => ?_
  simp only [entryWidth, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- **The partition and the matrix read are written in the code of Theorem 6.16 in polynomial
time.** -/
theorem labelQuery_mem_FP (hX : X ∈ FP) (hY : Y ∈ FP) :
    (fun z => labelQuery (X z) (Y z)) ∈ FP := by
  have hX1 : (fun w => X (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hX
  have hY1 : (fun w => Y (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hY
  have hB := entryWidth_unary hX hY
  have hanc := flatMap_range_mem_FP' (e := fun z e => Nat.toBitsLE (ancWidth (X z))
    (ancNum (X z) (Y z) e - 1)) (numPos_unary hX)
    (toBitsLE_mem_FP (ancWidth_unary hX1) ((ancNum_unary hX1 hY1 UnaryFn.idx).sub
      (UnaryFn.const 1)))
  have hent := flatMap_range_mem_FP' (e := fun z t =>
    [decide (entVal (X z) (Y z) t < 0)] ++ Nat.toBitsLE
      (entryWidth (dimW (X z) * dimW (X z)) (entVal (X z) (Y z))) (entVal (X z) (Y z) t).natAbs)
    ((dimW_unary hX).mul (dimW_unary hX))
    (Cobham.appendFn_mem_FP (entVal_neg_fpPred hX1 hY1 UnaryFn.idx).flag_mem_FP
      (toBitsLE_mem_FP (hB.comp pairFst_mem_FP) (natAbs_entVal_unary hX1 hY1 UnaryFn.idx)))
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (hB.replicate_mem_FP true)
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) (Cobham.appendFn_mem_FP hanc hent)))
    fun z => ?_
  simp only [labelQuery, dataBits, intField, List.cons_append, List.nil_append]

/-- The integer `j - 1`, tested by squares. -/
noncomputable def jPred (x η : List Bool) : ℤ := (jNum x η : ℤ) - 1

/-- `1 ≤ j ≤ |det 𝓔|` is `0 ≤ j - 1 < |det 𝓔|`. -/
theorem indexOK_iff_pred (x η : List Bool) :
    IndexOK x η ↔ (expMat x η).det ≠ 0 ∧ 0 ≤ jPred x η ∧ jPred x η < |(expMat x η).det| := by
  unfold IndexOK jPred
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, by omega⟩

/-- The working width of the test of the index. -/
noncomputable def idxWidth (x η : List Bool) : ℕ :=
  inverseWordWidth (dimW x) (cap x + numCls x + 1) 0 + 2 * (lastTok x η).length + 4

/-- Every entry read is at most `2^{cap + M + 1}` in absolute value. -/
theorem abs_entVal_le (x η : List Bool) (t : ℕ) :
    |entVal x η t| ≤ (2 : ℤ) ^ (cap x + numCls x + 1) := by
  have h1 : entNum x η t ≤ cap x := min_le_right _ _
  have h2 : cap x + numCls x + 1 < 2 ^ (cap x + numCls x + 1) := Nat.lt_two_pow_self
  have h3 : |entVal x η t| ≤ ((cap x + numCls x + 1 : ℕ) : ℤ) := by
    rw [abs_le]
    unfold entVal
    push_cast
    omega
  exact h3.trans (by exact_mod_cast h2.le)

/-- `j` is below `2` to the length of its code. -/
theorem jNum_lt (x η : List Bool) : jNum x η < 2 ^ (lastTok x η).length := by
  refine (Nat.fromBitsLE_lt_pow_length _).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
  rw [List.length_reverse, positiveDigits]
  exact (List.length_take_le' _ _).trans (by simp)

/-- The difference `(j - 1)² - det(𝓔)²` fits the working width. -/
theorem fits_index (x η : List Bool) :
    Fits (idxWidth x η) (jPred x η * jPred x η -
      safeInverseDen (fun a b => entVal x η (a * dimW x + b)) (dimW x)) := by
  have hden := safeInverseDen_abs_le (d := dimW x) (B := fun a b => entVal x η (a * dimW x + b))
    (fun a _ b _ => abs_entVal_le x η _)
  have hpos := safeInverseDen_pos (fun a b => entVal x η (a * dimW x + b)) (dimW x)
  set L := (lastTok x η).length
  have hh : (jNum x η : ℤ) < 2 ^ L := by exact_mod_cast jNum_lt x η
  have hh0 : (0 : ℤ) ≤ jNum x η := Int.natCast_nonneg _
  have hL : (1 : ℤ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  have hsq : jPred x η * jPred x η ≤ 2 ^ (2 * L) := by
    rw [two_mul, pow_add]
    unfold jPred
    nlinarith
  have hsq0 : 0 ≤ jPred x η * jPred x η := mul_self_nonneg _
  have hW1 : 2 * L + 1 ≤ idxWidth x η - 1 := by unfold idxWidth; omega
  have hW2 : inverseMinorExp (dimW x) (cap x + numCls x + 1) + 1 ≤ idxWidth x η - 1 := by
    unfold idxWidth inverseWordWidth; omega
  have p1 : (2 : ℤ) ^ (2 * L + 1) ≤ 2 ^ (idxWidth x η - 1) :=
    pow_le_pow_right₀ (by norm_num) hW1
  have p2 : (2 : ℤ) ^ (inverseMinorExp (dimW x) (cap x + numCls x + 1) + 1) ≤
      2 ^ (idxWidth x η - 1) := pow_le_pow_right₀ (by norm_num) hW2
  rw [pow_succ] at p1 p2
  rw [abs_of_pos hpos] at hden
  unfold Fits
  rw [abs_lt]
  constructor <;> nlinarith

/-- For `D ≠ 0` with `S = D²`: `0 ≤ h < |D|` is `0 ≤ h ∧ h² < S`. -/
theorem sq_index_iff (h D S : ℤ) (hS : D ≠ 0 → S = D ^ 2) :
    (D ≠ 0 ∧ 0 ≤ h ∧ h < |D|) ↔ D ≠ 0 ∧ 0 ≤ h ∧ h * h < S := by
  refine and_congr_right fun hne => and_congr_right fun h0 => ?_
  rw [hS hne, sq, ← abs_mul_abs_self D]
  exact mul_self_lt_mul_self_iff h0 (abs_nonneg _)

/-- `1 ≤ j ≤ |det 𝓔|` is `0 ≤ j - 1 ∧ (j - 1)² < det(𝓔)²` for a nonsingular `𝓔`. -/
theorem index_iff (x η : List Bool) :
    IndexOK x η ↔ (expMat x η).det ≠ 0 ∧ 0 ≤ jPred x η ∧
      jPred x η * jPred x η < safeInverseDen (fun a b => entVal x η (a * dimW x + b)) (dimW x) := by
  have hdet : (expMat x η).det = (Matrix.of fun a b : Fin (dimW x) =>
      entVal x η ((a : ℕ) * dimW x + (b : ℕ))).det := det_matOf_eq rfl _
  rw [indexOK_iff_pred]
  refine sq_index_iff _ _ _ fun hne => ?_
  rw [hdet] at hne ⊢
  rw [safeInverseDen_of_regular (fun a b => entVal x η (a * dimW x + b)) (dimW x) hne,
    inverseDen_eq_det_sq]

/-- **The test `1 ≤ j ≤ |det 𝓔|` is polynomial-time** (exact integer linear algebra). -/
theorem indexOK_fpPred (hX : X ∈ FP) (hY : Y ∈ FP) : FPPred fun z => IndexOK (X z) (Y z) := by
  have hX1 : (fun w => X (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hX
  have hY1 : (fun w => Y (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hY
  have hd := dimW_unary hX
  have hU := ((cap_unary hX).add (numCls_unary hX)).add (UnaryFn.const 1)
  have hWfun : ∀ {Z V : List Bool → List Bool}, Z ∈ FP → V ∈ FP →
      UnaryFn fun z => idxWidth (Z z) (V z) := fun hZ hV =>
    ((inverseWordWidth_unary (dimW_unary hZ) (((cap_unary hZ).add (numCls_unary hZ)).add
      (UnaryFn.const 1)) (UnaryFn.const 0)).add ((UnaryFn.const 2).mul
        (UnaryFn.length (lastTok_mem_FP hZ hV)))).add (UnaryFn.const 4)
  have hW := hWfun hX hY
  have hM : WordFn (fun w => idxWidth (X (pairFst w)) (Y (pairFst w))) fun w =>
      entVal (X (pairFst w)) (Y (pairFst w))
        ((pairSnd w).length / dimW (X (pairFst w)) * dimW (X (pairFst w)) +
          (pairSnd w).length % dimW (X (pairFst w))) :=
    entVal_wordFn (hWfun hX1 hY1) hX1 hY1 ((((UnaryFn.idx.div (dimW_unary hX1)).mul
      (dimW_unary hX1))).add (UnaryFn.idx.mod (dimW_unary hX1)))
  have hMat := matStr_mem_FP (W := fun z => idxWidth (X z) (Y z))
    (M := fun z a b => entVal (X z) (Y z) (a * dimW (X z) + b)) hd hd hM
  have hB : ∀ z a, a < dimW (X z) → ∀ b, b < dimW (X z) →
      |entVal (X z) (Y z) (a * dimW (X z) + b)| ≤ (2 : ℤ) ^ (cap (X z) + numCls (X z) + 1) :=
    fun z a _ b _ => abs_entVal_le _ _ _
  have hwidth : ∀ z, inverseWordWidth (dimW (X z)) (cap (X z) + numCls (X z) + 1) 0 ≤
      idxWidth (X z) (Y z) := fun z => by unfold idxWidth; omega
  have hdet := inverseNonsingular_fpPred (V := fun _ => 0)
    (B := fun z a b => entVal (X z) (Y z) (a * dimW (X z) + b)) hW hd hMat (fun _ => rfl) hB
    hwidth
  have hden := safeInverseDen_wordFn (V := fun _ => 0)
    (B := fun z a b => entVal (X z) (Y z) (a * dimW (X z) + b)) hW hd hMat (fun _ => rfl) hB
    hwidth
  have hnum := binaryValue_wordFn hW (jDigits_mem_FP hX hY) fun z => by
    rw [List.length_reverse]
    refine (List.length_take_le' _ _).trans ((by simp : _ ≤ (lastTok (X z) (Y z)).length).trans ?_)
    unfold idxWidth
    omega
  have hh : WordFn (fun z => idxWidth (X z) (Y z)) fun z => jPred (X z) (Y z) :=
    (hnum.sub (WordFn.const hW 1)).of_eq fun _ => rfl
  have hfit0 : ∀ z, Fits (idxWidth (X z) (Y z)) (0 - jPred (X z) (Y z)) := fun z => by
    have := fits_index (X z) (Y z)
    have hl := jNum_lt (X z) (Y z)
    unfold Fits at this ⊢
    have hW1 : (lastTok (X z) (Y z)).length + 1 ≤ idxWidth (X z) (Y z) - 1 := by
      unfold idxWidth; omega
    have p : (2 : ℤ) ^ ((lastTok (X z) (Y z)).length + 1) ≤ 2 ^ (idxWidth (X z) (Y z) - 1) :=
      pow_le_pow_right₀ (by norm_num) hW1
    have hl' : (jNum (X z) (Y z) : ℤ) < 2 ^ (lastTok (X z) (Y z)).length := by exact_mod_cast hl
    rw [pow_succ] at p
    have h1 : (1 : ℤ) ≤ 2 ^ (lastTok (X z) (Y z)).length := one_le_pow₀ (by norm_num)
    rw [abs_lt]
    unfold jPred
    constructor <;> nlinarith [Int.natCast_nonneg (jNum (X z) (Y z))]
  have hpos := FPPred.le_of_wordFn (WordFn.zero hW) hh hfit0
  have hlt := FPPred.lt_of_wordFn (hh.mul hh) hden fun z => fits_index _ _
  exact (hdet.and (hpos.and hlt)).of_iff fun z => (index_iff _ _).symm

/-- **The verifier of §6.4 is a polynomial-time test** when the procedure of Theorem 6.16 is. -/
theorem accepts_fpPred {test : Language} (htest : test ∈ P) :
    FPPred fun y => Accepts test (pairFst y) (pairSnd y) := by
  have hX : (fun y => rankCode (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP rankCode_mem_FP
  have hY := pairSnd_mem_FP
  have hlen := FPPred.eq (UnaryFn.length hY) (witLen_unary pairFst_mem_FP)
  have hq := (fpPred_of_mem_P htest).comp (mem_FP_pair hX (labelQuery_mem_FP hX hY))
  exact ((tripleChecks_fpPred hX).and (hlen.and ((tokensOK_fpPred hX hY).and
    ((blocksOK_fpPred hX hY).and ((indexOK_fpPred hX hY).and hq))))).of_iff
    fun _ => accepts_iff_at.symm

/-- **The verifier is in `P`** when the procedure of Theorem 6.16 is. -/
theorem verifier_mem_P {test : Language} (htest : test ∈ P) : verifier test ∈ P :=
  mem_P_of_fpPred ((accepts_fpPred htest).of_iff fun _ => Iff.rfl)

end Counting.Witness
