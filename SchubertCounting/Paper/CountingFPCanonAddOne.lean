module

public import SchubertCounting.Paper.CountingFPCanonArithCode

/-!
# Adding the empty word to a representation on codes

The inverse algorithm uses the direct sum with a one-state representation of the empty word.
A sign can be applied to the original start row before taking the sum.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix

/-- Number the extra state after the original states. -/
def addOneNum (d : ℕ) : Fin d ⊕ Unit ≃ Fin (d + 1) :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv

/-- One plus or minus the represented function. -/
def addOneRep {K : Type} [Field K] {g d : ℕ} (neg : Bool)
    (P : LinRep K (Fin g × Bool) (Fin d)) : LinRep K (Fin g × Bool) (Fin (d + 1)) :=
  ((LinRep.scaleRep (if neg then -1 else 1) P).addRep LinRep.oneRep).reindex (addOneNum d)

/-- Adding the one-state representation adds the empty-word indicator. -/
theorem addOneRep_eval {K : Type} [Field K] {g d : ℕ} (neg : Bool)
    (P : LinRep K (Fin g × Bool) (Fin d)) (w : List (Fin g × Bool)) :
    (addOneRep neg P).eval w = (if w = [] then 1 else 0) +
      (if neg then -P.eval w else P.eval w) := by
  cases neg <;> simp [addOneRep, LinRep.eval_reindex, LinRep.eval_addRep, LinRep.eval_scaleRep,
    LinRep.eval_oneRep, add_comm]

/-- Positive cycles persist under the signed empty-word sum. -/
theorem positiveCycles_addOneRep {K : Type} [Field K] {g d : ℕ} {a : Fin g → ℤ}
    (neg : Bool) (P : LinRep K (Fin g × Bool) (Fin d)) (h : P.PositiveCycles a) :
    (addOneRep neg P).PositiveCycles a :=
  LinRep.positiveCycles_reindex _ (LinRep.positiveCycles_addRep
    (LinRep.positiveCycles_scaleRep _ h) LinRep.positiveCycles_oneRep)

variable (F : FieldCode)

/-- Start entry in the direct sum with the empty word. -/
def addOneStartS (z s : List Bool) (R d i : ℕ) (neg : Bool) : List Bool :=
  if i < d then
    if neg then F.negC z (stE F z s R i) else stE F z s R i
  else if i = d then F.one z else F.zero z

/-- The transition entry in the direct sum with the empty word. -/
def addOneTransS (z s : List Bool) (R d l i j : ℕ) : List Bool :=
  if i < d ∧ j < d then trE F z s R l i j else F.zero z

/-- Terminal entry in the direct sum with the empty word. -/
def addOneTermS (z s : List Bool) (g R d i : ℕ) : List Bool :=
  if i < d then tmE F z s g R i else if i = d then F.one z else F.zero z

/-- The direct sum with the empty word on codes. -/
def addOneS (z s : List Bool) (g R : ℕ) (neg : Bool) : List Bool :=
  let d := uval s
  repFromEntries g (R + 1) (d + 1) (fun i => addOneStartS F z s R d i neg)
    (addOneTransS F z s R d) (addOneTermS F z s g R d)

section Spec

variable {F} {z : List Bool} {g R d : ℕ} (P : LinRep (F.K z) (Fin g × Bool) (Fin d))
  (hP : d ≤ R)

private theorem addOneNum_left (i : Fin d) : (addOneNum d (.inl i) : ℕ) = i := rfl

private theorem addOneNum_right (u : Unit) : (addOneNum d (.inr u) : ℕ) = d := by
  change d + ((Equiv.ofUnique Unit (Fin 1) u : Fin 1) : ℕ) = d
  have h := (Equiv.ofUnique Unit (Fin 1) u).isLt
  omega

include hP

private theorem addOneStartS_num (neg : Bool) (u : Fin d ⊕ Unit) :
    addOneStartS F z (repCode F z g R P) R d (addOneNum d u) neg = F.enc z
      (((LinRep.scaleRep (if neg then -1 else 1) P).addRep LinRep.oneRep).start u) := by
  cases u with
  | inl i =>
    rw [addOneStartS, addOneNum_left, ite_eq_left i.isLt, stE_repCode_fin P hP]
    cases neg
    · change F.enc z (P.start i) = F.enc z ((1 : F.K z) * P.start i)
      rw [one_mul]
    · change F.negC z (F.enc z (P.start i)) = F.enc z ((-1 : F.K z) * P.start i)
      rw [F.negC_enc, neg_one_mul]
  | inr u =>
    rw [addOneStartS, addOneNum_right, ite_eq_right (lt_irrefl d), ite_eq_left rfl, F.one_eq]
    rfl

private theorem addOneTermS_num (neg : Bool) (u : Fin d ⊕ Unit) :
    addOneTermS F z (repCode F z g R P) g R d (addOneNum d u) = F.enc z
      (((LinRep.scaleRep (if neg then -1 else 1) P).addRep LinRep.oneRep).term u) := by
  cases u with
  | inl i => rw [addOneTermS, addOneNum_left, ite_eq_left i.isLt, tmE_repCode_fin P hP]; rfl
  | inr u =>
    rw [addOneTermS, addOneNum_right, ite_eq_right (lt_irrefl d), ite_eq_left rfl, F.one_eq]
    rfl

private theorem addOneTransS_num (neg : Bool) (l : Fin g × Bool) (u v : Fin d ⊕ Unit) :
    addOneTransS F z (repCode F z g R P) R d (letIdx l) (addOneNum d u) (addOneNum d v) =
      F.enc z (((LinRep.scaleRep (if neg then -1 else 1) P).addRep LinRep.oneRep).trans l u v) := by
  unfold addOneTransS
  rcases u with i | i <;> rcases v with j | j
  · rw [addOneNum_left, addOneNum_left, ite_eq_left ⟨i.isLt, j.isLt⟩, trE_repCode_fin P hP]
    rfl
  · rw [addOneNum_left, addOneNum_right, ite_eq_right (fun h => (lt_irrefl d) h.2), F.zero_eq]
    rfl
  · rw [addOneNum_right, addOneNum_left, ite_eq_right (fun h => (lt_irrefl d) h.1), F.zero_eq]
    rfl
  · rw [addOneNum_right, ite_eq_right (fun h => (lt_irrefl d) h.1), F.zero_eq]
    rfl

/-- The direct sum on codes gives the numbered representation. -/
theorem addOneS_code (neg : Bool) :
    addOneS F z (repCode F z g R P) g R neg = repCode F z g (R + 1) (addOneRep neg P) := by
  rw [addOneS, uval_repCode P hP]
  apply repFromEntries_eq
  · intro i _
    by_cases hi : i < d + 1
    · obtain ⟨u, hu⟩ := (addOneNum d).surjective ⟨i, hi⟩
      have he : (addOneNum d u : ℕ) = i := congrArg Fin.val hu
      rw [padVec, dite_eq_left hi, ← hu, ← he]
      change _ = F.enc z (((LinRep.scaleRep (if neg then -1 else 1) P).addRep LinRep.oneRep).start
        ((addOneNum d).symm (addOneNum d u)))
      rw [Equiv.symm_apply_apply]
      exact addOneStartS_num P hP neg u
    · rw [padVec, dite_eq_right hi, addOneStartS, ite_eq_right (by omega), ite_eq_right (by omega),
        F.zero_eq]
  · intro l i j hl _ _
    let L := letOf l hl
    have hL : letIdx L = l := letIdx_letOf hl
    by_cases h : i < d + 1 ∧ j < d + 1
    · obtain ⟨u, hu⟩ := (addOneNum d).surjective ⟨i, h.1⟩
      obtain ⟨v, hv⟩ := (addOneNum d).surjective ⟨j, h.2⟩
      have eu : (addOneNum d u : ℕ) = i := congrArg Fin.val hu
      have ev : (addOneNum d v : ℕ) = j := congrArg Fin.val hv
      rw [padTrans, dite_eq_left hl, padMat, dite_eq_left h, ← hu, ← hv, ← eu, ← ev]
      change _ = F.enc z (((LinRep.scaleRep (if neg then -1 else 1) P).addRep LinRep.oneRep).trans
        L ((addOneNum d).symm (addOneNum d u)) ((addOneNum d).symm (addOneNum d v)))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simpa only [hL] using addOneTransS_num P hP neg L u v
    · rw [padTrans, dite_eq_left hl, padMat, dite_eq_right h, addOneTransS,
        ite_eq_right (fun ht => h ⟨by omega, by omega⟩), F.zero_eq]
  · intro i _
    by_cases hi : i < d + 1
    · obtain ⟨u, hu⟩ := (addOneNum d).surjective ⟨i, hi⟩
      have he : (addOneNum d u : ℕ) = i := congrArg Fin.val hu
      rw [padVec, dite_eq_left hi, ← hu, ← he]
      change _ = F.enc z (((LinRep.scaleRep (if neg then -1 else 1) P).addRep LinRep.oneRep).term
        ((addOneNum d).symm (addOneNum d u)))
      rw [Equiv.symm_apply_apply]
      exact addOneTermS_num P hP neg u
    · rw [padVec, dite_eq_right hi, addOneTermS, ite_eq_right (by omega), ite_eq_right (by omega),
        F.zero_eq]

end Spec

section Polytime

variable {F} {Z S : List Bool → List Bool} {G R D I J L : List Bool → ℕ}

private theorem addOneStartS_FP (hZ : Z ∈ FP) (hS : S ∈ FP) (hR : UnaryFn R)
    (hD : UnaryFn D) (hI : UnaryFn I) (neg : Bool) :
    (fun q => addOneStartS F (Z q) (S q) (R q) (D q) (I q) neg) ∈ FP := by
  have hst := stE_FP (F := F) hZ hS hR hI
  refine FPPred.ite_mem_FP (FPPred.lt hI hD) ?_
    (FPPred.ite_mem_FP (FPPred.eq hI hD) (F.one_FP' hZ) (F.zero_FP' hZ))
  cases neg
  · exact hst
  · exact F.negC_FP hZ hst

private theorem addOneTermS_FP (hZ : Z ∈ FP) (hS : S ∈ FP) (hG : UnaryFn G) (hR : UnaryFn R)
    (hD : UnaryFn D) (hI : UnaryFn I) :
    (fun q => addOneTermS F (Z q) (S q) (G q) (R q) (D q) (I q)) ∈ FP :=
  FPPred.ite_mem_FP ((FPPred.lt hI hD)) (tmE_FP hZ hS hG hR hI)
    (FPPred.ite_mem_FP (FPPred.eq hI hD) (F.one_FP' hZ) (F.zero_FP' hZ))

private theorem addOneTransS_FP (hZ : Z ∈ FP) (hS : S ∈ FP) (hR : UnaryFn R)
    (hD : UnaryFn D) (hL : UnaryFn L) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => addOneTransS F (Z q) (S q) (R q) (D q) (L q) (I q) (J q)) ∈ FP :=
  FPPred.ite_mem_FP ((FPPred.lt hI hD).and (FPPred.lt hJ hD)) (trE_FP hZ hS hR hL hI hJ)
    (F.zero_FP' hZ)

/-- The empty-word direct sum is polynomial-time on codes. -/
theorem addOneS_FP (hZ : Z ∈ FP) (hS : S ∈ FP) (hG : UnaryFn G) (hR : UnaryFn R) (neg : Bool) :
    (fun q => addOneS F (Z q) (S q) (G q) (R q) neg) ∈ FP := by
  have hw := hR.add (UnaryFn.const 1)
  have hW' := hw.comp pairFst_mem_FP
  have hs := hW'.mul hW'
  have hz := mem_FP_comp pairFst_mem_FP hZ
  have hS' := mem_FP_comp pairFst_mem_FP hS
  have hr := hR.comp pairFst_mem_FP
  have hd := uval_unary hS'
  exact repFromEntries_FP hG hw ((uval_unary hS).add (UnaryFn.const 1))
    (addOneStartS_FP hz hS' hr hd UnaryFn.idx neg)
    (addOneTransS_FP hz hS' hr hd (UnaryFn.idx.div hs)
      ((UnaryFn.idx.mod hs).div hW') ((UnaryFn.idx.mod hs).mod hW'))
    (addOneTermS_FP hz hS' (hG.comp pairFst_mem_FP) hr hd UnaryFn.idx)

end Polytime

end CanonFP
end Counting
