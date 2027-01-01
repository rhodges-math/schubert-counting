module

public import SchubertCounting.Paper.CountingFPCanonCancel
public import SchubertCounting.Paper.CountingFPCanonFilter

/-!
# The cut representation on codes

The cut representation has the two state spaces as its diagonal blocks. Its off-diagonal block
and the start row of the second block are computed using the cancellation matrix. Applying the
reduction filter gives a representation of the product.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix

variable (F : FieldCode)

/-- A start entry of the cut representation. -/
def cutStartS (z x c : List Bool) (Rx m n i : ℕ) : List Bool :=
  if i < m then stE F z x Rx i
  else if i < m + n then F.sumC z (fun k =>
    F.mul z (stE F z x Rx k) (F.ent z c n k (i - m))) m
  else F.zero z

/-- A transition entry of the cut representation. -/
def cutTransS (z x y c : List Bool) (Rx Ry m n l i j : ℕ) : List Bool :=
  if i < m then
    if j < m then trE F z x Rx l i j
    else if j < m + n then cancelLeftS F z x Rx m n l c i (j - m)
    else F.zero z
  else if i < m + n ∧ m ≤ j ∧ j < m + n then trE F z y Ry l (i - m) (j - m)
  else F.zero z

/-- A terminal entry of the cut representation. -/
def cutTermS (z y : List Bool) (g Ry m n i : ℕ) : List Bool :=
  if m ≤ i ∧ i < m + n then tmE F z y g Ry (i - m) else F.zero z

/-- The cut representation with its cancellation matrix, on codes. -/
def cutRepS (z x y : List Bool) (g Rx Ry : ℕ) : List Bool :=
  let m := uval x
  let n := uval y
  let c := cancelRunS F z x y g Rx Ry m n
  repFromEntries g (Rx + Ry) (m + n) (cutStartS F z x c Rx m n)
    (cutTransS F z x y c Rx Ry m n) (cutTermS F z y g Ry m n)

/-- The product representation, obtained by filtering the cut representation. -/
def prodRepS (z x y : List Bool) (g Rx Ry : ℕ) : List Bool :=
  filterRepS F z (cutRepS F z x y g Rx Ry) g (Rx + Ry)

section Spec

variable {F} {z : List Bool} {g Rx Ry m n : ℕ}
  (P : LinRep (F.K z) (Fin g × Bool) (Fin m)) (Q : LinRep (F.K z) (Fin g × Bool) (Fin n))
  (C : Matrix (Fin m) (Fin n) (F.K z)) (hP : m ≤ Rx) (hQ : n ≤ Ry)

private theorem sumNum_left (i : Fin m) :
    (finSumFinEquiv (Sum.inl i : Fin m ⊕ Fin n) : ℕ) = i := rfl

private theorem sumNum_right (i : Fin n) :
    (finSumFinEquiv (Sum.inr i : Fin m ⊕ Fin n) : ℕ) = m + i := rfl

include hP in
private theorem cutStartS_num (i : Fin m ⊕ Fin n) :
    cutStartS F z (repCode F z g Rx P) (F.matEnc z (padRect C) m n) Rx m n (finSumFinEquiv i) =
      F.enc z ((P.cutRep Q C).start i) := by
  cases i with
  | inl i => rw [cutStartS, sumNum_left, ite_eq_left i.isLt, stE_repCode_fin P hP]; rfl
  | inr i =>
    have hi := i.isLt
    rw [cutStartS, sumNum_right, ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
    change _ = F.enc z ((P.start ᵥ* C) i)
    rw [vecMul, dotProduct]
    refine sumC_fin F z fun k => ?_
    rw [stE_repCode_fin P hP k, FieldCode.ent_matEnc k.isLt i.isLt, F.mul_enc,
      padRect, dite_eq_left ⟨k.isLt, i.isLt⟩]

include hP hQ in
private theorem cutTransS_num (l : Fin g × Bool) (i j : Fin m ⊕ Fin n) :
    cutTransS F z (repCode F z g Rx P) (repCode F z g Ry Q) (F.matEnc z (padRect C) m n)
      Rx Ry m n (letIdx l) (finSumFinEquiv i) (finSumFinEquiv j) =
      F.enc z ((P.cutRep Q C).trans l i j) := by
  unfold cutTransS
  rcases i with i | i <;> rcases j with j | j
  · rw [sumNum_left, sumNum_left, ite_eq_left i.isLt, ite_eq_left j.isLt,
      trE_repCode_fin P hP l i j]
    rfl
  · have hj := j.isLt
    rw [sumNum_left, sumNum_right, ite_eq_left i.isLt, ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel_left, cancelLeftS_code P C hP l i j]
    rfl
  · have hj := j.isLt
    rw [sumNum_right, sumNum_left, ite_eq_right (by omega), ite_eq_right (by omega), F.zero_eq]
    rfl
  · have hi := i.isLt
    have hj := j.isLt
    rw [sumNum_right, sumNum_right, ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, trE_repCode_fin Q hQ l i j]
    rfl

include hQ in
private theorem cutTermS_num (i : Fin m ⊕ Fin n) :
    cutTermS F z (repCode F z g Ry Q) g Ry m n (finSumFinEquiv i) =
      F.enc z ((P.cutRep Q C).term i) := by
  cases i with
  | inl i =>
    rw [cutTermS, sumNum_left, ite_eq_right (fun h => i.isLt.not_ge h.1), F.zero_eq]
    rfl
  | inr i =>
    have hi := i.isLt
    rw [cutTermS, sumNum_right, ite_eq_left (by omega), Nat.add_sub_cancel_left,
      tmE_repCode_fin Q hQ i]
    rfl

include hP hQ in
/-- The cut representation on codes computes the numbered form of the cut representation. -/
theorem cutRepS_code :
    cutRepS F z (repCode F z g Rx P) (repCode F z g Ry Q) g Rx Ry =
      repCode F z g (Rx + Ry) ((P.cutRep Q (P.cancelMat Q)).reindex finSumFinEquiv) := by
  rw [cutRepS, uval_repCode P hP, uval_repCode Q hQ]
  dsimp only
  rw [cancelRunS_code P Q hP hQ]
  apply repFromEntries_eq
  · intro i _
    by_cases hi : i < m + n
    · obtain ⟨u, hu⟩ := finSumFinEquiv.surjective ⟨i, hi⟩
      have he : (finSumFinEquiv u : ℕ) = i := congrArg Fin.val hu
      rw [padVec, dite_eq_left hi, ← hu, ← he]
      change _ = F.enc z ((P.cutRep Q (P.cancelMat Q)).start
        (finSumFinEquiv.symm (finSumFinEquiv u)))
      rw [Equiv.symm_apply_apply]
      exact cutStartS_num P Q _ hP u
    · rw [padVec, dite_eq_right hi, cutStartS, ite_eq_right (by omega), ite_eq_right hi, F.zero_eq]
  · intro l i j hl _ _
    let L := letOf l hl
    have hL : letIdx L = l := letIdx_letOf hl
    by_cases h : i < m + n ∧ j < m + n
    · obtain ⟨u, hu⟩ := finSumFinEquiv.surjective ⟨i, h.1⟩
      obtain ⟨v, hv⟩ := finSumFinEquiv.surjective ⟨j, h.2⟩
      have eu : (finSumFinEquiv u : ℕ) = i := congrArg Fin.val hu
      have ev : (finSumFinEquiv v : ℕ) = j := congrArg Fin.val hv
      rw [padTrans, dite_eq_left hl, padMat, dite_eq_left h, ← hu, ← hv, ← eu, ← ev]
      change _ = F.enc z ((P.cutRep Q (P.cancelMat Q)).trans L
        (finSumFinEquiv.symm (finSumFinEquiv u)) (finSumFinEquiv.symm (finSumFinEquiv v)))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simpa only [hL] using cutTransS_num P Q _ hP hQ L u v
    · rw [padTrans, dite_eq_left hl, padMat, dite_eq_right h, cutTransS]
      split_ifs <;> first | exact F.zero_eq _ | omega
  · intro i _
    by_cases hi : i < m + n
    · obtain ⟨u, hu⟩ := finSumFinEquiv.surjective ⟨i, hi⟩
      have he : (finSumFinEquiv u : ℕ) = i := congrArg Fin.val hu
      rw [padVec, dite_eq_left hi, ← hu, ← he]
      change _ = F.enc z ((P.cutRep Q (P.cancelMat Q)).term
        (finSumFinEquiv.symm (finSumFinEquiv u)))
      rw [Equiv.symm_apply_apply]
      exact cutTermS_num P Q _ hQ u
    · rw [padVec, dite_eq_right hi, cutTermS, ite_eq_right (fun h => hi h.2), F.zero_eq]

/-- The product representation with the cut states and the filter states numbered. -/
def numProdRep : LinRep (F.K z) (Fin g × Bool) (Fin (filterWidth g (m + n))) :=
  (((P.cutRep Q (P.cancelMat Q)).reindex finSumFinEquiv).filter).reindex (filterNum g (m + n))

include hP hQ in
/-- The coded product representation computes the numbered form of the filtered cut sum. -/
theorem prodRepS_code :
    prodRepS F z (repCode F z g Rx P) (repCode F z g Ry Q) g Rx Ry =
      repCode F z g (filterWidth g (Rx + Ry)) (numProdRep P Q) := by
  rw [prodRepS, cutRepS_code P Q hP hQ, filterRepS_code _ (Nat.add_le_add hP hQ)]
  rfl

/-- The numbering and the cut-state permutation preserve the product evaluation. -/
theorem numProdRep_eval (w : List (Fin g × Bool)) :
    (numProdRep P Q).eval w = (P.prodRep Q).eval w := by
  classical
  rw [numProdRep, LinRep.prodRep, LinRep.eval_reindex, LinRep.eval_filter, LinRep.eval_filter,
    LinRep.eval_reindex]

end Spec

section Polytime

variable {F} {Z X Y C : List Bool → List Bool} {G Rx Ry M N L I J : List Bool → ℕ}

private theorem cutStartS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hC : C ∈ FP) (hRx : UnaryFn Rx)
    (hM : UnaryFn M) (hN : UnaryFn N) (hI : UnaryFn I) :
    (fun q => cutStartS F (Z q) (X q) (C q) (Rx q) (M q) (N q) (I q)) ∈ FP := by
  have hz := mem_FP_comp pairFst_mem_FP hZ
  exact FPPred.ite_mem_FP (FPPred.lt hI hM) (stE_FP hZ hX hRx hI)
    (FPPred.ite_mem_FP (FPPred.lt hI (hM.add hN))
      (F.sumC_FP hZ hM (F.mul_FP hz
        (stE_FP hz (mem_FP_comp pairFst_mem_FP hX) (hRx.comp pairFst_mem_FP) UnaryFn.idx)
        (F.ent_FP hz (mem_FP_comp pairFst_mem_FP hC) (hN.comp pairFst_mem_FP) UnaryFn.idx
          ((hI.sub hM).comp pairFst_mem_FP))))
      (F.zero_FP' hZ))

private theorem cutTransS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP) (hC : C ∈ FP)
    (hRx : UnaryFn Rx) (hRy : UnaryFn Ry) (hM : UnaryFn M) (hN : UnaryFn N)
    (hL : UnaryFn L) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => cutTransS F (Z q) (X q) (Y q) (C q) (Rx q) (Ry q) (M q) (N q)
      (L q) (I q) (J q)) ∈ FP := by
  have hmn := hM.add hN
  have hz := F.zero_FP' hZ
  exact FPPred.ite_mem_FP (FPPred.lt hI hM)
    (FPPred.ite_mem_FP (FPPred.lt hJ hM) (trE_FP hZ hX hRx hL hI hJ)
      (FPPred.ite_mem_FP (FPPred.lt hJ hmn)
        (cancelLeftS_FP hZ hX hC hRx hM hN hL hI (hJ.sub hM)) hz))
    (FPPred.ite_mem_FP ((FPPred.lt hI hmn).and ((FPPred.le hM hJ).and (FPPred.lt hJ hmn)))
      (trE_FP hZ hY hRy hL (hI.sub hM) (hJ.sub hM)) hz)

private theorem cutTermS_FP (hZ : Z ∈ FP) (hY : Y ∈ FP) (hG : UnaryFn G) (hRy : UnaryFn Ry)
    (hM : UnaryFn M) (hN : UnaryFn N) (hI : UnaryFn I) :
    (fun q => cutTermS F (Z q) (Y q) (G q) (Ry q) (M q) (N q) (I q)) ∈ FP :=
  FPPred.ite_mem_FP ((FPPred.le hM hI).and (FPPred.lt hI (hM.add hN)))
    (tmE_FP hZ hY hG hRy (hI.sub hM)) (F.zero_FP' hZ)

/-- The cut representation of the product is computed in polynomial time on codes. -/
theorem cutRepS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP)
    (hG : UnaryFn G) (hRx : UnaryFn Rx) (hRy : UnaryFn Ry) :
    (fun q => cutRepS F (Z q) (X q) (Y q) (G q) (Rx q) (Ry q)) ∈ FP := by
  have hw := hRx.add hRy
  have hW' := hw.comp pairFst_mem_FP
  have hsq := hW'.mul hW'
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hX' := mem_FP_comp pairFst_mem_FP hX
  have hY' := mem_FP_comp pairFst_mem_FP hY
  have hR' := hRx.comp pairFst_mem_FP
  have hT' := hRy.comp pairFst_mem_FP
  have hm := uval_unary hX
  have hn := uval_unary hY
  have hM' := uval_unary hX'
  have hN' := uval_unary hY'
  have hc := mem_FP_comp pairFst_mem_FP (cancelRunS_FP (F := F) hZ hX hY hG hRx hRy hm hn)
  exact repFromEntries_FP hG hw (hm.add hn)
    (cutStartS_FP hZ' hX' hc hR' hM' hN' UnaryFn.idx)
    (cutTransS_FP hZ' hX' hY' hc hR' hT' hM' hN' (UnaryFn.idx.div hsq)
      ((UnaryFn.idx.mod hsq).div hW') ((UnaryFn.idx.mod hsq).mod hW'))
    (cutTermS_FP hZ' hY' (hG.comp pairFst_mem_FP) hT' hM' hN' UnaryFn.idx)

/-- The filtered product representation is computed in polynomial time. -/
theorem prodRepS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP)
    (hG : UnaryFn G) (hRx : UnaryFn Rx) (hRy : UnaryFn Ry) :
    (fun q => prodRepS F (Z q) (X q) (Y q) (G q) (Rx q) (Ry q)) ∈ FP :=
  filterRepS_FP hZ (cutRepS_FP hZ hX hY hG hRx hRy) hG (hRx.add hRy)

end Polytime

end CanonFP
end Counting
