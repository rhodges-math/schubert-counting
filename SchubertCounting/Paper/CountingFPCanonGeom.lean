module

public import SchubertCounting.Paper.CountingFPCanonStack
public import SchubertCounting.Paper.CountingFPCanonRestart

/-!
# Collecting the restart representation

The start row is multiplied by the empty-stack return matrix. Each restart transition is
followed by the return matrix of its new top. The terminal column is unchanged.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix

variable (F : FieldCode)

/-- The collected start entry. -/
def collectStartS (z x c : List Bool) (R d i : ℕ) : List Bool :=
  if i < d then F.sumC z (fun k =>
    F.mul z (stE F z x R k) (stackAtS F z d c 0 k i)) d
  else F.zero z

/-- A collected transition entry. -/
def collectTransS (z x c : List Bool) (R d l i j : ℕ) : List Bool :=
  if i < d ∧ j < d then matMulAtS F z d (trE F z x R l) (stackAtS F z d c (l + 1)) i j
  else F.zero z

/-- The restart representation collected with its return matrices. -/
def geomRepS (z x : List Bool) (g R : ℕ) : List Bool :=
  let d := uval x
  let N := restartRepS F z x g R
  let C := stackRunS F z N g R d
  repFromEntries g R d (collectStartS F z x C R d)
    (collectTransS F z N C R d) (tmE F z x g R)

section Spec
variable {F} {z : List Bool} {g R d : ℕ} (P : LinRep (F.K z) (Fin g × Bool) (Fin d))
  (hP : d ≤ R)
include hP

private theorem collectStartS_code
    (C : Option (Fin g × Bool) → Matrix (Fin d) (Fin d) (F.K z)) (i : Fin d) :
    collectStartS F z (repCode F z g R P) (stackCode F z g C) R d i =
      F.enc z ((P.start ᵥ* C none) i) := by
  rw [collectStartS, ite_eq_left i.isLt, vecMul, dotProduct]
  refine sumC_fin F z fun k => ?_
  rw [stE_repCode_fin P hP k, ← stackMarker_none g, stackAtS_code, F.mul_enc]

private theorem collectTransS_code
    (C : Option (Fin g × Bool) → Matrix (Fin d) (Fin d) (F.K z)) (l : Fin g × Bool)
    (i j : Fin d) : collectTransS F z (repCode F z g R P) (stackCode F z g C) R d (letIdx l) i j =
      F.enc z ((P.trans l * C (some l)) i j) := by
  rw [collectTransS, ite_eq_left ⟨i.isLt, j.isLt⟩, ← stackMarker_some l]
  exact matMulAtS_enc (P.trans l) (C (some l)) i j (trE_repCode_fin P hP l i)
    fun k => stackAtS_code F C (some l) k j

/-- The collected restart code represents the corresponding linear representation. -/
theorem geomRepS_code :
    geomRepS F z (repCode F z g R P) g R = repCode F z g R P.geomRep := by
  rw [geomRepS, uval_repCode P hP, restartRepS_code P hP]
  dsimp only
  rw [stackRunS_code P.restart hP]
  apply repFromEntries_eq
  · intro i _
    by_cases hi : i < d
    · rw [padVec, dite_eq_left hi]
      exact collectStartS_code P hP P.restart.stackMat ⟨i, hi⟩
    · rw [padVec, dite_eq_right hi, collectStartS, ite_eq_right hi, F.zero_eq]
  · intro l i j hl _ _
    let L := letOf l hl
    have hL : letIdx L = l := letIdx_letOf hl
    rw [padTrans, dite_eq_left hl]
    by_cases h : i < d ∧ j < d
    · rw [padMat, dite_eq_left h]
      exact show _ = F.enc z ((P.restart.trans L * P.restart.stackMat (some L))
        ⟨i, h.1⟩ ⟨j, h.2⟩) from by
        simpa only [hL] using collectTransS_code P.restart hP P.restart.stackMat L
          ⟨i, h.1⟩ ⟨j, h.2⟩
    · rw [padMat, dite_eq_right h, collectTransS, ite_eq_right h, F.zero_eq]
  · intro i hi
    exact tmE_repCode P hP hi

end Spec

section Polytime

variable {F} {Z X C : List Bool → List Bool} {G R D L I J : List Bool → ℕ}

private theorem collectStartS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hC : C ∈ FP)
    (hR : UnaryFn R) (hD : UnaryFn D) (hI : UnaryFn I) :
    (fun q => collectStartS F (Z q) (X q) (C q) (R q) (D q) (I q)) ∈ FP := by
  have hz := mem_FP_comp pairFst_mem_FP hZ
  exact FPPred.ite_mem_FP (FPPred.lt hI hD)
    (F.sumC_FP hZ hD (F.mul_FP hz (stE_FP hz (mem_FP_comp pairFst_mem_FP hX)
      (hR.comp pairFst_mem_FP) UnaryFn.idx)
      (stackAtS_FP hz (mem_FP_comp pairFst_mem_FP hC) (hD.comp pairFst_mem_FP)
        (UnaryFn.const 0) UnaryFn.idx (hI.comp pairFst_mem_FP))))
    (F.zero_FP' hZ)

private theorem collectTransS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hC : C ∈ FP)
    (hR : UnaryFn R) (hD : UnaryFn D) (hL : UnaryFn L) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => collectTransS F (Z q) (X q) (C q) (R q) (D q) (L q) (I q) (J q)) ∈ FP := by
  have hA : EntriesFP (fun q => trE F (Z q) (X q) (R q) (L q)) := fun hQ hi hj =>
    trE_FP (mem_FP_comp hQ hZ) (mem_FP_comp hQ hX) (hR.comp hQ) (hL.comp hQ) hi hj
  have hB : EntriesFP (fun q => stackAtS F (Z q) (D q) (C q) (L q + 1)) := fun hQ hi hj =>
    stackAtS_FP (mem_FP_comp hQ hZ) (mem_FP_comp hQ hC) (hD.comp hQ)
      ((hL.add (UnaryFn.const 1)).comp hQ) hi hj
  exact FPPred.ite_mem_FP ((FPPred.lt hI hD).and (FPPred.lt hJ hD))
    ((hA.mul hB hZ hD) id_mem_FP hI hJ) (F.zero_FP' hZ)

/-- The collected restart representation is computed in polynomial time. -/
theorem geomRepS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hG : UnaryFn G) (hR : UnaryFn R) :
    (fun q => geomRepS F (Z q) (X q) (G q) (R q)) ∈ FP := by
  have hd := uval_unary hX
  have hn := restartRepS_FP (F := F) hZ hX hG hR
  have hc := stackRunS_FP (F := F) hZ hn hG hR hd
  have hz := mem_FP_comp pairFst_mem_FP hZ
  have hx := mem_FP_comp pairFst_mem_FP hX
  have hN := mem_FP_comp pairFst_mem_FP hn
  have hC := mem_FP_comp pairFst_mem_FP hc
  have hD' := hd.comp pairFst_mem_FP
  have hR' := hR.comp pairFst_mem_FP
  have hsq := hR'.mul hR'
  exact repFromEntries_FP hG hR hd (collectStartS_FP hz hx hC hR' hD' UnaryFn.idx)
    (collectTransS_FP hz hN hC hR' hD' (UnaryFn.idx.div hsq)
      ((UnaryFn.idx.mod hsq).div hR') ((UnaryFn.idx.mod hsq).mod hR'))
    (tmE_FP hz hx (hG.comp pairFst_mem_FP) hR' UnaryFn.idx)

end Polytime

end CanonFP
end Counting
