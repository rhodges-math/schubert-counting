module

public import SchubertCounting.Paper.CountingPrimeReader
public import SchubertCounting.Paper.CountingPrimeReadCodeFP

/-!
# The reading at `θ = 0` in polynomial time

`Counting.primeReader_mem_FP`: the string reading is polynomial-time (every check is a bounded
quantifier over unary bounds of polynomial-time tests on the codes), as needed
for the reading at `θ = 0` in polynomial time (`PrimeReadFP`).
-/

@[expose] public section

namespace Counting

open Complexity

section Helpers

variable {n : List Bool → ℕ} {P : List Bool → ℕ → Prop}

private theorem fp_forall (hn : UnaryFn n) (hP : FPPred fun w => P (pairFst w) (pairSnd w).length) :
    FPPred fun z => ∀ i < n z, P z i :=
  (FPPred.forall_lt hn hP).of_iff fun z => by
    simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

private theorem fp_exists (hn : UnaryFn n) (hP : FPPred fun w => P (pairFst w) (pairSnd w).length) :
    FPPred fun z => ∃ i < n z, P z i :=
  (FPPred.exists_lt hn hP).of_iff fun z => by
    simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

private theorem unary_count [∀ z, DecidablePred (P z)] (hn : UnaryFn n)
    (hP : FPPred fun w => P (pairFst w) (pairSnd w).length) :
    UnaryFn fun z => ((Finset.range (n z)).filter (P z)).card :=
  (hn.count hP).of_eq fun z => by
    simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

end Helpers

variable {X Y A B : List Bool → List Bool} {I J N Q : List Bool → ℕ}

private theorem comp_fp {f g : List Bool → List Bool} (hf : f ∈ FP) (hg : g ∈ FP) :
    (fun z => g (f z)) ∈ FP :=
  mem_FP_comp hf hg

private theorem fst_comp (hX : X ∈ FP) : (fun w => X (pairFst w)) ∈ FP :=
  comp_fp pairFst_mem_FP hX

private theorem fst2_comp (hX : X ∈ FP) : (fun w => X (pairFst (pairFst w))) ∈ FP :=
  fst_comp (fst_comp hX)

private theorem rdTrip_mem : rdTrip ∈ FP := by
  have h := comp_fp (comp_fp pairFst_mem_FP pairFst_mem_FP) pairFst_mem_FP
  exact h

private theorem rdLab_mem : rdLab ∈ FP := by
  have h := comp_fp (comp_fp pairFst_mem_FP pairFst_mem_FP) pairSnd_mem_FP
  exact h

private theorem rdOut_mem : rdOut ∈ FP :=
  tail_mem_FP pairSnd_mem_FP

/-- The triple code read is polynomial-time. -/
theorem rdTrip_comp (hX : X ∈ FP) : (fun z => rdTrip (X z)) ∈ FP := comp_fp hX rdTrip_mem

/-- The label code read is polynomial-time. -/
theorem rdLab_comp (hX : X ∈ FP) : (fun z => rdLab (X z)) ∈ FP := comp_fp hX rdLab_mem

/-- The prime read is polynomial-time. -/
theorem rdPrime_unary (hX : X ∈ FP) : UnaryFn fun z => rdPrime (X z) := by
  have h := UnaryFn.length (comp_fp (comp_fp hX pairFst_mem_FP) pairSnd_mem_FP)
  exact h

/-- The output read is polynomial-time. -/
theorem rdOut_comp (hX : X ∈ FP) : (fun z => rdOut (X z)) ∈ FP := comp_fp hX rdOut_mem

/-- The anchor indices read are polynomial-time. -/
theorem rdAnc_unary (hX : X ∈ FP) (hI : UnaryFn I) : UnaryFn fun z => rdAnc (X z) (I z) :=
  ancRead_unary (rdTrip_comp hX) (Cobham.appendFn_mem_FP
    ((hWidth_unary (rdTrip_comp hX)).replicate_mem_FP false) (rdLab_comp hX)) hI

/-- The number of classes read is polynomial-time. -/
theorem rdNum_unary (hX : X ∈ FP) : UnaryFn fun z => rdNum (X z) :=
  unary_count (P := fun z k => rdAnc (X z) k = k) (numPos_unary (rdTrip_comp hX))
    (FPPred.eq (rdAnc_unary (fst_comp hX) UnaryFn.index) UnaryFn.index)

/-- The anchor columns read are polynomial-time. -/
theorem rdCls_unary (hX : X ∈ FP) (hI : UnaryFn I) : UnaryFn fun z => rdCls (X z) (I z) :=
  unary_count (P := fun z k => rdAnc (X z) k = k) (rdAnc_unary hX hI)
    (FPPred.eq (rdAnc_unary (fst_comp hX) UnaryFn.index) UnaryFn.index)

/-- The size `ℓ` read is polynomial-time. -/
theorem rdEll_unary (hX : X ∈ FP) : UnaryFn fun z => rdEll (X z) :=
  UnaryFn.length (comp_fp (rdOut_comp hX) pairFst_mem_FP)

private theorem snd3_mem_FP : (fun x => pairSnd (pairSnd (pairSnd x))) ∈ FP := by
  have h := comp_fp (comp_fp pairSnd_mem_FP pairSnd_mem_FP) pairSnd_mem_FP
  exact h

private theorem rdChi_mem : rdChi ∈ FP := by
  have h := comp_fp (comp_fp rdOut_mem snd3_mem_FP) pairFst_mem_FP
  exact h

private theorem rdTab_mem : rdTab ∈ FP := by
  have h := comp_fp (comp_fp rdOut_mem snd3_mem_FP) pairSnd_mem_FP
  exact h

/-- The code of `χ` read is polynomial-time. -/
theorem rdChi_comp (hX : X ∈ FP) : (fun z => rdChi (X z)) ∈ FP := comp_fp hX rdChi_mem

/-- The entry codes read are polynomial-time. -/
theorem rdEnt_comp (hX : X ∈ FP) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun z => rdEnt (X z) (I z) (J z)) ∈ FP :=
  nthBlock_mem_FP (nthBlock_mem_FP (comp_fp hX rdTab_mem) hI) hJ

/-- The numerator codes read are polynomial-time. -/
theorem rdNumC_comp (hX : X ∈ FP) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun z => rdNumC (X z) (I z) (J z)) ∈ FP :=
  comp_fp (rdEnt_comp hX (hI.mul (rdEll_unary hX)) (hJ.mul (rdEll_unary hX))) pairFst_mem_FP

/-- The denominator codes read are polynomial-time. -/
theorem rdDenC_comp (hX : X ∈ FP) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun z => rdDenC (X z) (I z) (J z)) ∈ FP :=
  comp_fp (rdEnt_comp hX (hI.mul (rdEll_unary hX)) (hJ.mul (rdEll_unary hX))) pairSnd_mem_FP

/-- The vanishing of a coefficient code is polynomial-time. -/
theorem codeCoefZero_fpPred (hN : UnaryFn N) (hA : A ∈ FP) (hI : UnaryFn I) :
    FPPred fun z => CodeCoefZero (N z) (A z) (I z) :=
  coeffZero_fpPred hA hN hI

/-- Regularity on codes is polynomial-time. -/
theorem codeReg_fpPred (hN : UnaryFn N) (hA : A ∈ FP) (hB : B ∈ FP) :
    FPPred fun z => CodeReg (N z) (A z) (B z) :=
  fp_forall (P := fun z i => CodeCoefZero (N z) (A z) i) (trailOf_unary hB hN)
    (codeCoefZero_fpPred hN.lift (fst_comp hA) UnaryFn.index)

/-- The vanishing of the value at zero on codes is polynomial-time. -/
theorem codeValZero_fpPred (hN : UnaryFn N) (hA : A ∈ FP) (hB : B ∈ FP) :
    FPPred fun z => CodeValZero (N z) (A z) (B z) :=
  (codeCoefZero_fpPred hN hA (trailOf_unary hB hN)).or
    (codeCoefZero_fpPred hN hB (trailOf_unary hB hN))

/-- Membership of the value at zero in `𝔽_p` on codes is polynomial-time. -/
theorem codeValPrime_fpPred (hN : UnaryFn N) (hQ : UnaryFn Q) (hA : A ∈ FP) (hB : B ∈ FP) :
    FPPred fun z => CodeValPrime (N z) (Q z) (A z) (B z) := by
  have hT := trailOf_unary hB hN
  refine (codeCoefZero_fpPred hN hB hT).or (fp_exists (P := fun z c => ∀ l < N z,
    polyCoord (A z) (trailOf (B z) (N z)) l = c * polyCoord (B z) (trailOf (B z) (N z)) l % Q z)
    hQ (fp_forall (P := fun w l => polyCoord (A (pairFst w)) (trailOf (B (pairFst w))
      (N (pairFst w))) l = (pairSnd w).length * polyCoord (B (pairFst w))
        (trailOf (B (pairFst w)) (N (pairFst w))) l % Q (pairFst w)) hN.lift ?_))
  exact FPPred.eq (polyCoord_unary (fst2_comp hA) hT.lift.lift UnaryFn.index)
    ((UnaryFn.index.lift.mul (polyCoord_unary (fst2_comp hB) hT.lift.lift UnaryFn.index)).mod
      hQ.lift.lift)

/-- The length of the input. -/
private theorem len_unary : UnaryFn fun z : List Bool => z.length := UnaryFn.length id_mem_FP

/-- **The checks at `θ = 0` on strings are polynomial-time.** -/
theorem readChecks_fpPred : FPPred ReadChecks := by
  have h1 : FPPred fun z => 0 < rdEll z := FPPred.lt (UnaryFn.const 0) (rdEll_unary id_mem_FP)
  have h2 : FPPred fun z => ∀ r < z.length, ∀ c < z.length,
      CodeReg z.length (pairFst (rdEnt z r c)) (pairSnd (rdEnt z r c)) :=
    fp_forall (P := fun z r => ∀ c < z.length,
        CodeReg z.length (pairFst (rdEnt z r c)) (pairSnd (rdEnt z r c))) len_unary
      (fp_forall (P := fun w c => CodeReg (pairFst w).length
          (pairFst (rdEnt (pairFst w) (pairSnd w).length c))
          (pairSnd (rdEnt (pairFst w) (pairSnd w).length c))) len_unary.lift
        (codeReg_fpPred len_unary.lift.lift
          (comp_fp (rdEnt_comp (fst2_comp id_mem_FP) UnaryFn.index.lift UnaryFn.index)
            pairFst_mem_FP)
          (comp_fp (rdEnt_comp (fst2_comp id_mem_FP) UnaryFn.index.lift UnaryFn.index)
            pairSnd_mem_FP)))
  have h3 : FPPred fun z =>
      ¬ CodeCoefZero z.length (pairFst (rdChi z)) (trailOf (pairSnd (rdChi z)) z.length) :=
    (codeCoefZero_fpPred len_unary (comp_fp (rdChi_comp id_mem_FP) pairFst_mem_FP)
      (trailOf_unary (comp_fp (rdChi_comp id_mem_FP) pairSnd_mem_FP) len_unary)).not
  have h4 : FPPred fun z => ∀ i < numPos (rdTrip z), ∀ j < rdNum z,
      CodeValPrime z.length (rdPrime z) (rdNumC z i j) (rdDenC z i j) :=
    fp_forall (P := fun z i => ∀ j < rdNum z,
        CodeValPrime z.length (rdPrime z) (rdNumC z i j) (rdDenC z i j))
      (numPos_unary (rdTrip_comp id_mem_FP))
      (fp_forall (P := fun w j => CodeValPrime (pairFst w).length (rdPrime (pairFst w))
          (rdNumC (pairFst w) (pairSnd w).length j) (rdDenC (pairFst w) (pairSnd w).length j))
        (rdNum_unary (fst_comp id_mem_FP))
        (codeValPrime_fpPred len_unary.lift.lift (rdPrime_unary (fst2_comp id_mem_FP))
          (rdNumC_comp (fst2_comp id_mem_FP) UnaryFn.index.lift UnaryFn.index)
          (rdDenC_comp (fst2_comp id_mem_FP) UnaryFn.index.lift UnaryFn.index)))
  have h5 : FPPred fun z => ∀ i < numPos (rdTrip z), ∀ j < rdNum z, j ≠ rdCls z i →
      CodeValZero z.length (rdNumC z i j) (rdDenC z i j) :=
    fp_forall (P := fun z i => ∀ j < rdNum z, j ≠ rdCls z i →
        CodeValZero z.length (rdNumC z i j) (rdDenC z i j))
      (numPos_unary (rdTrip_comp id_mem_FP))
      (fp_forall (P := fun w j => j ≠ rdCls (pairFst w) (pairSnd w).length →
          CodeValZero (pairFst w).length (rdNumC (pairFst w) (pairSnd w).length j)
            (rdDenC (pairFst w) (pairSnd w).length j))
        (rdNum_unary (fst_comp id_mem_FP))
        (((FPPred.eq UnaryFn.index (rdCls_unary (fst2_comp id_mem_FP) UnaryFn.index.lift)).or
          (codeValZero_fpPred len_unary.lift.lift
            (rdNumC_comp (fst2_comp id_mem_FP) UnaryFn.index.lift UnaryFn.index)
            (rdDenC_comp (fst2_comp id_mem_FP) UnaryFn.index.lift UnaryFn.index))).of_iff
          fun _ => or_iff_not_imp_left))
  exact (h1.and (h2.and (h3.and (h4.and h5)))).of_iff fun _ => Iff.rfl

open Classical in
/-- **The string reading at `θ = 0` is polynomial-time.** -/
theorem primeReader_mem_FP : primeReader ∈ FP := by
  have hb : FPPred fun w => ¬ CodeValZero (pairFst w).length
      (rdNumC (pairFst w) (pairSnd w).length (rdCls (pairFst w) (pairSnd w).length))
      (rdDenC (pairFst w) (pairSnd w).length (rdCls (pairFst w) (pairSnd w).length)) :=
    (codeValZero_fpPred len_unary.lift
      (rdNumC_comp (fst_comp id_mem_FP) UnaryFn.index (rdCls_unary (fst_comp id_mem_FP)
        UnaryFn.index))
      (rdDenC_comp (fst_comp id_mem_FP) UnaryFn.index (rdCls_unary (fst_comp id_mem_FP)
        UnaryFn.index))).not
  have hbits := bitwise_mem_FP (numPos_unary (rdTrip_comp id_mem_FP)).mem_FP hb.flag_mem_FP
    (b := fun z i => decide ¬ CodeValZero z.length (rdNumC z i (rdCls z i))
      (rdDenC z i (rdCls z i))) fun x i => by
      simp only [pairFst_pair, pairSnd_pair, List.length_replicate]
  exact FPPred.ite_mem_FP readChecks_fpPred (comp_fp hbits (Cobham.cons_mem_FP true))
    (constFn_mem_FP [false])

end Counting
