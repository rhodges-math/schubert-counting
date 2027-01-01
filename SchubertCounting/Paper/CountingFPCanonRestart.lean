module

public import SchubertCounting.Paper.CountingFPCanonMatrix

/-!
# The restart transitions on codes

A transition is followed either by keeping the state or by finishing the factor and starting
another one. Multiplication by the identity plus the terminal/start outer product combines
these two contributions.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix

variable (F : FieldCode)

/-- The entry of the identity plus the terminal/start outer product. -/
def restartRightS (z x : List Bool) (g R i j : ℕ) : List Bool :=
  F.addC z (diagEntryS F z i j) (F.mul z (tmE F z x g R i) (stE F z x R j))

/-- A restart transition entry. -/
def restartTransS (z x : List Bool) (g R d l i j : ℕ) : List Bool :=
  if i < d ∧ j < d then
    matMulAtS F z d (trE F z x R l) (restartRightS F z x g R) i j
  else F.zero z

/-- The restart representation, on codes. -/
def restartRepS (z x : List Bool) (g R : ℕ) : List Bool :=
  let d := uval x
  repFromEntries g R d (stE F z x R) (restartTransS F z x g R d) (tmE F z x g R)

section Spec

variable {F} {z : List Bool} {g R d : ℕ} (P : LinRep (F.K z) (Fin g × Bool) (Fin d))
  (hP : d ≤ R)
include hP

private theorem restartRightS_code (i j : Fin d) :
    restartRightS F z (repCode F z g R P) g R i j =
      F.enc z ((1 + vecMulVec P.term P.start) i j) := by
  rw [restartRightS, diagEntryS_enc i j, tmE_repCode_fin P hP i, stE_repCode_fin P hP j,
    F.mul_enc, F.addC_enc, Matrix.add_apply, vecMulVec_apply]

/-- The restart code gives the representation with the updated transitions. -/
theorem restartRepS_code :
    restartRepS F z (repCode F z g R P) g R = repCode F z g R P.restart := by
  rw [restartRepS, uval_repCode P hP]
  refine repFromEntries_eq _ (fun i hi => stE_repCode P hP hi) ?_
    (fun i hi => tmE_repCode P hP hi)
  intro l i j hl _ _
  let L := letOf l hl
  have hL : letIdx L = l := letIdx_letOf hl
  rw [padTrans, dite_eq_left hl]
  by_cases h : i < d ∧ j < d
  · rw [restartTransS, ite_eq_left h, padMat, dite_eq_left h]
    change _ = F.enc z ((P.trans L * (1 + vecMulVec P.term P.start)) ⟨i, h.1⟩ ⟨j, h.2⟩)
    refine matMulAtS_enc (P.trans L) (1 + vecMulVec P.term P.start) ⟨i, h.1⟩ ⟨j, h.2⟩
      (fun k => ?_) (fun k => restartRightS_code P hP k ⟨j, h.2⟩)
    simpa only [hL] using trE_repCode_fin P hP L ⟨i, h.1⟩ k
  · rw [restartTransS, ite_eq_right h, padMat, dite_eq_right h, F.zero_eq]

end Spec

section Polytime

variable {F} {Z X : List Bool → List Bool} {G R D L I J : List Bool → ℕ}

private theorem restartRightS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hG : UnaryFn G) (hR : UnaryFn R)
    (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => restartRightS F (Z q) (X q) (G q) (R q) (I q) (J q)) ∈ FP :=
  F.addC_FP hZ (diagEntryS_FP hZ hI hJ)
    (F.mul_FP hZ (tmE_FP hZ hX hG hR hI) (stE_FP hZ hX hR hJ))

private theorem restartTransS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hG : UnaryFn G)
    (hR : UnaryFn R) (hD : UnaryFn D) (hL : UnaryFn L) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => restartTransS F (Z q) (X q) (G q) (R q) (D q) (L q) (I q) (J q)) ∈ FP := by
  have hA : EntriesFP (fun q => trE F (Z q) (X q) (R q) (L q)) :=
    fun hC hI hJ => trE_FP (mem_FP_comp hC hZ) (mem_FP_comp hC hX)
      (hR.comp hC) (hL.comp hC) hI hJ
  have hB : EntriesFP (fun q => restartRightS F (Z q) (X q) (G q) (R q)) :=
    fun hC hI hJ => restartRightS_FP (mem_FP_comp hC hZ) (mem_FP_comp hC hX)
      (hG.comp hC) (hR.comp hC) hI hJ
  exact FPPred.ite_mem_FP ((FPPred.lt hI hD).and (FPPred.lt hJ hD))
    ((hA.mul hB hZ hD) id_mem_FP hI hJ) (F.zero_FP' hZ)

/-- The restart representation is computed in polynomial time on codes. -/
theorem restartRepS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hG : UnaryFn G) (hR : UnaryFn R) :
    (fun q => restartRepS F (Z q) (X q) (G q) (R q)) ∈ FP := by
  have hz := mem_FP_comp pairFst_mem_FP hZ
  have hx := mem_FP_comp pairFst_mem_FP hX
  have hg := hG.comp pairFst_mem_FP
  have hr := hR.comp pairFst_mem_FP
  have hs := hr.mul hr
  exact repFromEntries_FP hG hR (uval_unary hX) (stE_FP hz hx hr UnaryFn.idx)
    (restartTransS_FP hz hx hg hr (uval_unary hx) (UnaryFn.idx.div hs)
      ((UnaryFn.idx.mod hs).div hr) ((UnaryFn.idx.mod hs).mod hr))
    (tmE_FP hz hx hg hr UnaryFn.idx)

end Polytime

end CanonFP
end Counting
