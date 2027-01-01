module

public import SchubertCounting.Paper.CountingFPImpTestS

/-!
# The improving-product tests in polynomial time

Each test uses four chain-rank queries. The chains and the reading rows are written in
polynomial time from the word codes.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open FPLinearAlgebra Complexity LinearProgramming SkewFP CanonFP

variable {F : FieldCode} {G D : List Bool → ℕ}

/-- Comparing two rank increments on codes is a polynomial-time predicate. -/
theorem chainGainLtS_pred (O : CanonOps F G D (fun _ _ => 0)) (hG : UnaryFn G) (hD : UnaryFn D)
    {Z Sg Ys Rows Tags Rows' Tags' : List Bool → List Bool} {E M N H S R R' : List Bool → ℕ}
    (hZ : Z ∈ FP) (hSg : Sg ∈ FP) (hYs : Ys ∈ FP)
    (hRows : Rows ∈ FP) (hTags : Tags ∈ FP) (hRows' : Rows' ∈ FP) (hTags' : Tags' ∈ FP)
    (hE : UnaryFn E) (hM : UnaryFn M) (hN : UnaryFn N) (hH : UnaryFn H)
    (hS : UnaryFn S) (hR : UnaryFn R) (hR' : UnaryFn R') :
    FPPred fun q => chainGainLtS O (Z q) (Sg q) (Ys q) (Rows q) (Tags q) (Rows' q) (Tags' q)
      (E q) (M q) (N q) (H q) (S q) (R q) (R' q) = true := by
  have ht : FPPred fun _ => true = true :=
    (FPPred.eq (UnaryFn.const 1) (UnaryFn.const 1)).of_iff fun _ => by simp
  have hf : FPPred fun _ => false = true :=
    (FPPred.eq (UnaryFn.const 0) (UnaryFn.const 1)).of_iff fun _ => by simp
  have xa := chainRkS_unary O hG hD hZ hSg hYs hRows hTags hE hM hN hH hS hR ht
  have xb := chainRkS_unary O hG hD hZ hSg hYs hRows hTags hE hM hN hH hS hR hf
  have va := chainRkS_unary O hG hD hZ hSg hYs hRows' hTags' hE hM hN hH hS hR' ht
  have vb := chainRkS_unary O hG hD hZ hSg hYs hRows' hTags' hE hM hN hH hS hR' hf
  exact (FPPred.lt (xa.add vb) (va.add xb)).of_iff fun _ => by simp [chainGainLtS]

/-- The improving test is a polynomial-time predicate on codes. -/
theorem testImprovingS_pred (O : CanonOps F G D (fun _ _ => 0)) (hG : UnaryFn G) (hD : UnaryFn D)
    {Z Sg Ys W : List Bool → List Bool} {E M N H S J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hSg : Sg ∈ FP) (hYs : Ys ∈ FP) (hW : W ∈ FP)
    (hE : UnaryFn E) (hM : UnaryFn M) (hN : UnaryFn N) (hH : UnaryFn H)
    (hS : UnaryFn S) (hJ : UnaryFn J) :
    FPPred fun q => testImprovingS O (Z q) (Sg q) (Ys q) (W q)
      (E q) (M q) (N q) (H q) (S q) (J q) = true := by
  have hg := hE.mul (hH.mul hH)
  have h0 := UnaryFn.const 0
  have h1 := UnaryFn.const 1
  have hr := emptyRowsS_FP hg hS
  exact chainGainLtS_pred O hG hD hZ hSg hYs
    (appendWordS_FP hg hS hr (appS_FP hg hS hW hJ)) (readTagsS_FP hg hS h0 h0)
    (appendWordS_FP hg hS hr hW) (readTagsS_FP hg hS h0 (hJ.add h1))
    hE hM hN hH hS h1 h1

/-- The retaining test is a polynomial-time predicate on codes. -/
theorem testRetainS_pred (O : CanonOps F G D (fun _ _ => 0)) (hG : UnaryFn G) (hD : UnaryFn D)
    {Z Sg Ys Rows W : List Bool → List Bool} {E M N H S J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hSg : Sg ∈ FP) (hYs : Ys ∈ FP) (hRows : Rows ∈ FP) (hW : W ∈ FP)
    (hE : UnaryFn E) (hM : UnaryFn M) (hN : UnaryFn N) (hH : UnaryFn H)
    (hS : UnaryFn S) (hJ : UnaryFn J) :
    FPPred fun q => testRetainS O (Z q) (Sg q) (Ys q) (Rows q) (W q)
      (E q) (M q) (N q) (H q) (S q) (J q) = true := by
  have hg := hE.mul (hH.mul hH)
  have h0 := UnaryFn.const 0
  have h1 := UnaryFn.const 1
  have hr := uval_unary hRows
  exact chainGainLtS_pred O hG hD hZ hSg hYs hRows (readTagsS_FP hg hS hr h0)
    (appendWordS_FP hg hS hRows hW) (readTagsS_FP hg hS hr (hJ.add h1))
    hE hM hN hH hS hr (hr.add h1)

end FPNormRank

end Counting
