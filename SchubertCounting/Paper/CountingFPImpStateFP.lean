module

public import SchubertCounting.Paper.CountingFPImpState
public import SchubertCounting.Paper.CountingFPImpTestFP

/-!
# The improving-product loop in polynomial time

The two scans use polynomial-time bounded search. Each update writes a state at fixed width,
so the whole search is a polynomial-time bounded iteration.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open FPLinearAlgebra Complexity LinearProgramming SkewFP CanonFP

/-- The payload width of a search state is polynomial-time in the two sizes. -/
theorem impPayloadLen_unary {G N : List Bool → ℕ} (hG : UnaryFn G) (hN : UnaryFn N) :
    UnaryFn fun q => impPayloadLen (G q) (N q) :=
  (hN.add (UnaryFn.const 1)).add
    (hN.mul (hN.mul (((UnaryFn.const 2).mul hG).add (UnaryFn.const 1))))

/-- Writing a search state is polynomial-time. -/
theorem packImpState_FP {G N T : List Bool → ℕ} {W : List Bool → List Bool}
    (hG : UnaryFn G) (hN : UnaryFn N) (hT : UnaryFn T) (hW : W ∈ FP) :
    (fun q => packImpState (G q) (N q) (T q) (W q)) ∈ FP :=
  Cobham.appendFn_mem_FP (ucode_FP (UnaryFn.const 3) (hT.min (UnaryFn.const 2)))
    (fitTo_mem_FP (impPayloadLen_unary hG hN) hW)

/-- Reading the returned product from a search state is polynomial-time. -/
theorem readImpWordS_FP {G N : List Bool → ℕ} {S : List Bool → List Bool}
    (hG : UnaryFn G) (hN : UnaryFn N) (hS : S ∈ FP) :
    (fun q => readImpWordS (G q) (N q) (S q)) ∈ FP :=
  FPPred.ite_mem_FP (FPPred.eq (uval_unary hS) (UnaryFn.const 1))
    (take_mem_FP (drop_mem_FP hS (UnaryFn.const 3))
      (hN.mul (((UnaryFn.const 2).mul hG).add (UnaryFn.const 1))))
    (constFn_mem_FP [])

variable {F : FieldCode} {G D : List Bool → ℕ}

/-- The scan for an improving product is polynomial-time. -/
theorem firstImprovingS_unary (O : CanonOps F G D (fun _ _ => 0)) (hG : UnaryFn G) (hD : UnaryFn D)
    {Z Sg Ys Rows : List Bool → List Bool} {E M N H S : List Bool → ℕ}
    (hZ : Z ∈ FP) (hSg : Sg ∈ FP) (hYs : Ys ∈ FP) (hRows : Rows ∈ FP)
    (hE : UnaryFn E) (hM : UnaryFn M) (hN : UnaryFn N) (hH : UnaryFn H) (hS : UnaryFn S) :
    UnaryFn fun q => firstImprovingS O (Z q) (Sg q) (Ys q) (Rows q)
      (E q) (M q) (N q) (H q) (S q) := by
  have hg := hE.mul (hH.mul hH)
  have hg' := hg.comp pairFst_mem_FP
  have hS' := hS.comp pairFst_mem_FP
  have hRows' := mem_FP_comp pairFst_mem_FP hRows
  have hw := wordAt_FP hg' hS' hRows' (UnaryFn.idx.div hg')
  have hj := (UnaryFn.const 2).mul (UnaryFn.idx.mod hg')
  unfold firstImprovingS
  refine UnaryFn.firstIdx_of_iff ((uval_unary hRows).mul hg)
    (testImprovingS_pred O hG hD (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hSg)
      (mem_FP_comp pairFst_mem_FP hYs) hw (hE.comp pairFst_mem_FP) (hM.comp pairFst_mem_FP)
      (hN.comp pairFst_mem_FP) (hH.comp pairFst_mem_FP) hS' hj) ?_
  intro q j _
  simp

/-- The scan for an extension of the retained span is polynomial-time. -/
theorem firstRetainS_unary (O : CanonOps F G D (fun _ _ => 0)) (hG : UnaryFn G) (hD : UnaryFn D)
    {Z Sg Ys Rows : List Bool → List Bool} {E M N H S : List Bool → ℕ}
    (hZ : Z ∈ FP) (hSg : Sg ∈ FP) (hYs : Ys ∈ FP) (hRows : Rows ∈ FP)
    (hE : UnaryFn E) (hM : UnaryFn M) (hN : UnaryFn N) (hH : UnaryFn H) (hS : UnaryFn S) :
    UnaryFn fun q => firstRetainS O (Z q) (Sg q) (Ys q) (Rows q)
      (E q) (M q) (N q) (H q) (S q) := by
  have hg := hE.mul (hH.mul hH)
  have hg' := hg.comp pairFst_mem_FP
  have hS' := hS.comp pairFst_mem_FP
  have hRows' := mem_FP_comp pairFst_mem_FP hRows
  have hw := wordAt_FP hg' hS' hRows' (UnaryFn.idx.div hg')
  have hj := (UnaryFn.const 2).mul (UnaryFn.idx.mod hg')
  unfold firstRetainS
  refine UnaryFn.firstIdx_of_iff ((uval_unary hRows).mul hg)
    (testRetainS_pred O hG hD (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hSg)
      (mem_FP_comp pairFst_mem_FP hYs) hRows' hw (hE.comp pairFst_mem_FP) (hM.comp pairFst_mem_FP)
      (hN.comp pairFst_mem_FP) (hH.comp pairFst_mem_FP) hS' hj) ?_
  intro q j _
  simp

/-- One step of the improving-product search on codes is polynomial-time. -/
theorem impStepS_FP (O : CanonOps F G D (fun _ _ => 0)) (hG : UnaryFn G) (hD : UnaryFn D)
    {Z Sg Ys State : List Bool → List Bool} {E M N H S : List Bool → ℕ}
    (hZ : Z ∈ FP) (hSg : Sg ∈ FP) (hYs : Ys ∈ FP) (hState : State ∈ FP)
    (hE : UnaryFn E) (hM : UnaryFn M) (hN : UnaryFn N) (hH : UnaryFn H) (hS : UnaryFn S) :
    (fun q => impStepS O (Z q) (Sg q) (Ys q) (State q) (E q) (M q) (N q) (H q) (S q)) ∈ FP := by
  have hg := hE.mul (hH.mul hH)
  have hRows := drop_mem_FP hState (UnaryFn.const 3)
  have hb := (uval_unary hRows).mul hg
  have hi := firstImprovingS_unary O hG hD hZ hSg hYs hRows hE hM hN hH hS
  have hr := firstRetainS_unary O hG hD hZ hSg hYs hRows hE hM hN hH hS
  have hwi := appS_FP hg hS (wordAt_FP hg hS hRows (hi.div hg)) ((UnaryFn.const 2).mul (hi.mod hg))
  have hwr := appS_FP hg hS (wordAt_FP hg hS hRows (hr.div hg)) ((UnaryFn.const 2).mul (hr.mod hg))
  unfold impStepS
  exact FPPred.ite_mem_FP (FPPred.eq (uval_unary hState) (UnaryFn.const 0))
    (FPPred.ite_mem_FP (FPPred.lt hi hb) (packImpState_FP hg hS (UnaryFn.const 1) hwi)
      (FPPred.ite_mem_FP (FPPred.lt hr hb)
        (packImpState_FP hg hS (UnaryFn.const 0) (appendWordS_FP hg hS hRows hwr))
        (packImpState_FP hg hS (UnaryFn.const 2) (constFn_mem_FP [])))) hState

/-- The initial search state can be written in polynomial time. -/
theorem initImpStateS_FP {E H S : List Bool → ℕ} (hE : UnaryFn E) (hH : UnaryFn H)
    (hS : UnaryFn S) : (fun q => initImpStateS (E q) (H q) (S q)) ∈ FP := by
  have hg := hE.mul (hH.mul hH)
  exact packImpState_FP hg hS (UnaryFn.const 0)
    (appendWordS_FP hg hS (emptyRowsS_FP hg hS) (emptyW_FP hg hS))

/-- **The improving-product search is polynomial-time on codes.** -/
theorem impRunS_FP (O : CanonOps F G D (fun _ _ => 0)) (hG : UnaryFn G) (hD : UnaryFn D)
    {Z Sg Ys : List Bool → List Bool} {E M N H : List Bool → ℕ}
    (hZ : Z ∈ FP) (hSg : Sg ∈ FP) (hYs : Ys ∈ FP)
    (hE : UnaryFn E) (hM : UnaryFn M) (hN : UnaryFn N) (hH : UnaryFn H) :
    (fun q => impRunS O (Z q) (Sg q) (Ys q) (E q) (M q) (N q) (H q)) ∈ FP := by
  have hg := hE.mul (hH.mul hH)
  have hS := (hN.mul hH).add (UnaryFn.const 2)
  unfold impRunS
  refine readImpWordS_FP hg hS (loopN_mem_FP ?_ (initImpStateS_FP hE hH hS)
    ((hN.mul hH).add (UnaryFn.const 1))
    ((UnaryFn.const 3).add (impPayloadLen_unary hg hS)) ?_ ?_)
  · exact impStepS_FP O hG hD (mem_FP_comp ctx₂_mem_FP hZ) (mem_FP_comp ctx₂_mem_FP hSg)
      (mem_FP_comp ctx₂_mem_FP hYs) (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
      (hE.comp ctx₂_mem_FP) (hM.comp ctx₂_mem_FP) (hN.comp ctx₂_mem_FP) (hH.comp ctx₂_mem_FP)
      (hS.comp ctx₂_mem_FP)
  · intro q i state hs
    exact impStepS_length O _ _ _ state _ _ _ _ _ hs
  · intro q
    unfold initImpStateS
    rw [length_packImpState]

end FPNormRank

end Counting
