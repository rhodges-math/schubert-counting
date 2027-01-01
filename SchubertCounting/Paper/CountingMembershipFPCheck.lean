module

public import SchubertCounting.Paper.CountingMembershipFP
public import SchubertCounting.RelativizedClasses.DecisionBridge

/-!
# The verifier of §6.4 runs in polynomial time

"Inversion counting and the sorted prefix criterion give polynomial-time tests"; the code of the
decoded data is written in polynomial time; `det 𝓔` is computed by exact integer linear algebra
(fraction-free elimination on the Gram matrix, `LinearProgramming.safeInverseDen_wordFn`); and
the test of Theorem 6.16 is in `P`. Hence the verifier is in `P` (`verifier_mem_P`).
-/

@[expose] public section

namespace Counting

open Complexity Encodings Sandwich LinearProgramming RelativizedClasses

variable {X Y : List Bool → List Bool}

/-- The width of the decoded entries is polynomial-time. -/
theorem entryWidthRead_unary (hX : X ∈ FP) (hY : Y ∈ FP) :
    UnaryFn fun z => entryWidth (dimW (X z) * dimW (X z)) (entRead (X z) (Y z)) := by
  have hX1 : (fun w => X (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hX
  have hY1 : (fun w => Y (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hY
  refine (UnaryFn.bmax ((dimW_unary hX).mul (dimW_unary hX))
    (magRead_unary hX1 hY1 UnaryFn.idx).size).of_eq fun z => ?_
  simp only [entryWidth, natAbs_entRead, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- **The code of the decoded data is written in polynomial time.** -/
theorem recode_mem_FP (hX : X ∈ FP) (hY : Y ∈ FP) : (fun z => recode (X z) (Y z)) ∈ FP := by
  have hX1 : (fun w => X (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hX
  have hY1 : (fun w => Y (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hY
  have hB := entryWidthRead_unary hX hY
  have hB1 := hB.comp pairFst_mem_FP
  have hanc := flatMap_range_mem_FP' (e := fun z e => Nat.toBitsLE (ancWidth (X z))
    (ancRead (X z) (Y z) e)) (numPos_unary hX)
    (toBitsLE_mem_FP (ancWidth_unary hX1) (ancRead_unary hX1 hY1 UnaryFn.idx))
  have hneg : FPPred fun w => entRead (X (pairFst w)) (Y (pairFst w)) (pairSnd w).length < 0 :=
    ((signRead_fpPred hX1 hY1 UnaryFn.idx).and (FPPred.lt (UnaryFn.const 0)
      (magRead_unary hX1 hY1 UnaryFn.idx))).of_iff fun w => (entRead_neg_iff _ _ _).symm
  have hent := flatMap_range_mem_FP' (e := fun z t =>
    [decide (entRead (X z) (Y z) t < 0)] ++ Nat.toBitsLE
      (entryWidth (dimW (X z) * dimW (X z)) (entRead (X z) (Y z))) (magRead (X z) (Y z) t))
    ((dimW_unary hX).mul (dimW_unary hX))
    (Cobham.appendFn_mem_FP hneg.flag_mem_FP
      (toBitsLE_mem_FP hB1 (magRead_unary hX1 hY1 UnaryFn.idx)))
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (hB.replicate_mem_FP true)
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) (Cobham.appendFn_mem_FP hanc hent)))
    fun z => ?_
  simp only [recode, dataBits, intField, natAbs_entRead, List.cons_append, List.nil_append]

/-- The anchor checks are polynomial-time. -/
theorem anchorsOK_fpPred (hX : X ∈ FP) (hY : Y ∈ FP) :
    FPPred fun z => AnchorsOK (X z) (Y z) := by
  have hX1 : (fun w => X (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hX
  have hY1 : (fun w => Y (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hY
  have ha := ancRead_unary hX1 hY1 UnaryFn.idx
  have haa := ancRead_unary hX1 hY1 ha
  have hall := FPPred.forall_lt (numPos_unary hX)
    ((FPPred.lt ha (numPos_unary hX1)).and ((FPPred.le ha UnaryFn.idx).and (FPPred.eq haa ha)))
  have hcount := FPPred.eq ((numPos_unary hX).count (FPPred.eq ha UnaryFn.idx))
    (numCls_unary hX)
  refine (hall.and hcount).of_iff fun z => ?_
  simp only [AnchorsOK, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The bounds on the entries are polynomial-time. -/
theorem magBound_fpPred (hX : X ∈ FP) (hY : Y ∈ FP) :
    FPPred fun z => ∀ t < dimW (X z) * dimW (X z), magRead (X z) (Y z) t ≤ numCls (X z) := by
  have hX1 : (fun w => X (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hX
  have hY1 : (fun w => Y (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hY
  refine (FPPred.forall_lt ((dimW_unary hX).mul (dimW_unary hX))
    (FPPred.le (magRead_unary hX1 hY1 UnaryFn.idx) (numCls_unary hX1))).of_iff fun z => ?_
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The canonical-form check is polynomial-time. -/
theorem canonical_fpPred (hX : X ∈ FP) (hY : Y ∈ FP) :
    FPPred fun z => Canonical (X z) (Y z) := by
  have hR := recode_mem_FP hX hY
  have hL := UnaryFn.length hR
  have hH := hWidth_unary hX
  exact ((FPPred.eqString (take_mem_FP (drop_mem_FP hY hH) hL) hR).and
    (FPPred.eqString (drop_mem_FP hY (hH.add hL))
      (((UnaryFn.length hY).sub (hH.add hL)).replicate_mem_FP false))).of_iff fun z => Iff.rfl

/-- The working width of the determinant test. -/
noncomputable def detWidth (x : List Bool) : ℕ :=
  inverseWordWidth (dimW x) (numCls x + 1) 0 + 2 * hWidth x + 2

/-- Every decoded entry is at most `2^{m+1}` in absolute value. -/
theorem abs_entMat_le (x η : List Bool) (a b : ℕ) :
    |entMat x η a b| ≤ (2 : ℤ) ^ (numCls x + 1) := by
  have h1 : |entMat x η a b| = (magRead x η (a * dimW x + b) : ℤ) := by
    rw [entMat, Int.abs_eq_natAbs, natAbs_entRead]
  have h2 : magRead x η (a * dimW x + b) ≤ numCls x + 1 := min_le_right _ _
  have h3 : numCls x + 1 < 2 ^ (numCls x + 1) := Nat.lt_two_pow_self
  rw [h1]
  exact_mod_cast (h2.trans h3.le)

/-- The integer `h` is below `2^H`. -/
theorem hRead_lt (x η : List Bool) : hRead x η < 2 ^ hWidth x :=
  (Nat.fromBitsLE_lt_pow_length _).trans_le
    (Nat.pow_le_pow_right (by norm_num) (List.length_take_le _ _))

/-- The difference `h² - det(𝓔)²` fits the working width. -/
theorem fits_index (x η : List Bool) :
    Fits (detWidth x) ((hRead x η : ℤ) * hRead x η - safeInverseDen (entMat x η) (dimW x)) := by
  have hden := safeInverseDen_abs_le (d := dimW x) (fun a _ b _ => abs_entMat_le x η a b)
  have hpos := safeInverseDen_pos (entMat x η) (dimW x)
  have hh : (hRead x η : ℤ) < 2 ^ hWidth x := by exact_mod_cast hRead_lt x η
  have hh0 : (0 : ℤ) ≤ hRead x η := Int.natCast_nonneg _
  have hsq : (hRead x η : ℤ) * hRead x η < 2 ^ (2 * hWidth x) := by
    rw [two_mul, pow_add]
    exact mul_lt_mul'' hh hh hh0 hh0
  have hW1 : 2 * hWidth x ≤ detWidth x - 1 := by unfold detWidth; omega
  have hW2 : inverseMinorExp (dimW x) (numCls x + 1) < detWidth x - 1 := by
    unfold detWidth inverseWordWidth; omega
  have p1 : (2 : ℤ) ^ (2 * hWidth x) ≤ 2 ^ (detWidth x - 1) :=
    pow_le_pow_right₀ (by norm_num) hW1
  have p2 : (2 : ℤ) ^ inverseMinorExp (dimW x) (numCls x + 1) < 2 ^ (detWidth x - 1) :=
    pow_lt_pow_right₀ (by norm_num) hW2
  rw [abs_of_pos hpos] at hden
  unfold Fits
  rw [abs_lt]
  constructor <;> nlinarith

/-- **The test `0 ≤ h < |det 𝓔|` is polynomial-time** (exact integer linear algebra). -/
theorem indexOK_fpPred (hX : X ∈ FP) (hY : Y ∈ FP) :
    FPPred fun z => IndexOK (X z) (Y z) := by
  have hX1 : (fun w => X (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hX
  have hY1 : (fun w => Y (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hY
  have hd := dimW_unary hX
  have hWfun : ∀ {Z : List Bool → List Bool}, Z ∈ FP → UnaryFn fun z => detWidth (Z z) :=
    fun hZ => ((inverseWordWidth_unary (dimW_unary hZ)
      ((numCls_unary hZ).add (UnaryFn.const 1)) (UnaryFn.const 0)).add
        ((UnaryFn.const 2).mul (hWidth_unary hZ))).add (UnaryFn.const 2)
  have hW := hWfun hX
  have hM : WordFn (fun w => detWidth (X (pairFst w))) fun w =>
      entMat (X (pairFst w)) (Y (pairFst w)) ((pairSnd w).length / dimW (X (pairFst w)))
        ((pairSnd w).length % dimW (X (pairFst w))) :=
    (entRead_wordFn (hWfun hX1) hX1 hY1 UnaryFn.idx).of_eq fun w => by
      rw [entMat, Nat.div_add_mod']
  have hMat := matStr_mem_FP (W := fun z => detWidth (X z))
    (M := fun z a b => entMat (X z) (Y z) a b) hd hd hM
  have hB : ∀ z a, a < dimW (X z) → ∀ b, b < dimW (X z) →
      |entMat (X z) (Y z) a b| ≤ (2 : ℤ) ^ (numCls (X z) + 1) :=
    fun z a _ b _ => abs_entMat_le _ _ a b
  have hwidth : ∀ z, inverseWordWidth (dimW (X z)) (numCls (X z) + 1) 0 ≤ detWidth (X z) :=
    fun z => by unfold detWidth; omega
  have hdet := inverseNonsingular_fpPred (U := fun z => numCls (X z) + 1) (V := fun _ => 0)
    (B := fun z => entMat (X z) (Y z)) hW hd hMat (fun _ => rfl) hB hwidth
  have hden := safeInverseDen_wordFn (U := fun z => numCls (X z) + 1) (V := fun _ => 0)
    (B := fun z => entMat (X z) (Y z)) hW hd hMat (fun _ => rfl) hB hwidth
  have hh := hRead_wordFn hW hX hY fun z => by unfold detWidth; omega
  exact (hdet.and (FPPred.lt_of_wordFn (hh.mul hh) hden fun z => fits_index _ _)).of_iff
    fun z => Iff.rfl

/-- **The verifier of §6.4 is a polynomial-time test** when the test of Theorem 6.16 is. -/
theorem accepts_fpPred {test : Language} (htest : test ∈ P) :
    FPPred fun y => Accepts test (pairFst y) (pairSnd y) := by
  have hX := pairFst_mem_FP
  have hY := pairSnd_mem_FP
  have hvalid := validPermutationTriple_fpPred.comp (icode_comp hX)
  have hone := FPPred.eq (rk_unary hX) (UnaryFn.const 1)
  have hzero := FPPred.eqString hY ((UnaryFn.length hY).replicate_mem_FP false)
  have hbal := FPPred.eq (invCount_unary hX (UnaryFn.const 2))
    ((invCount_unary hX (UnaryFn.const 0)).add (invCount_unary hX (UnaryFn.const 1)))
  have hquery := (fpPred_of_mem_P htest).comp (mem_FP_pair hX (recode_mem_FP hX hY))
  exact (hvalid.and ((hone.and hzero).or (hone.not.and (hbal.and
    ((bruhatTest_fpPred hX (UnaryFn.const 0)).and ((bruhatTest_fpPred hX (UnaryFn.const 1)).and
      ((anchorsOK_fpPred hX hY).and ((magBound_fpPred hX hY).and ((canonical_fpPred hX hY).and
        ((indexOK_fpPred hX hY).and hquery)))))))))).of_iff fun y => Iff.rfl

/-- **The verifier is in `P`** when the test of Theorem 6.16 is. -/
theorem verifier_mem_P {test : Language} (htest : test ∈ P) : verifier test ∈ P :=
  mem_P_of_fpPred ((accepts_fpPred htest).of_iff fun _ => Iff.rfl)

end Counting
