module

public import SchubertCounting.Paper.CountingFPCanonArithCode

/-!
# The cancellation matrix on codes

For each signed letter, multiply the current rectangular matrix by the letter matrix of the
first representation on the left and that of the inverse letter of the second representation on
the right. Add the outer product of the first terminal column and the second start row.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix

variable (F : FieldCode)

/-- A rectangular matrix extended to natural indices by zero. -/
def padRect {K : Type*} [Zero K] {m n : ℕ} (C : Matrix (Fin m) (Fin n) K) (i j : ℕ) : K :=
  if h : i < m ∧ j < n then C ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- One entry of the product of a letter matrix with the rectangular matrix. -/
def cancelLeftS (z x : List Bool) (R m n l : ℕ) (c : List Bool) (i j : ℕ) : List Bool :=
  F.sumC z (fun k => F.mul z (trE F z x R l i k) (F.ent z c n k j)) m

/-- One entry of the term with letter `l` in the cancellation matrix. -/
def cancelTermS (z x y : List Bool) (Rx Ry m n l : ℕ) (c : List Bool) (i j : ℕ) : List Bool :=
  F.sumC z (fun k => F.mul z (cancelLeftS F z x Rx m n l c i k)
    (trE F z y Ry (invLetterNum l) k j)) n

/-- One updated entry of the cancellation matrix. -/
def cancelEntryS (z x y : List Bool) (g Rx Ry m n : ℕ) (c : List Bool) (i j : ℕ) : List Bool :=
  fitTo (F.w z) (F.addC z (F.mul z (tmE F z x g Rx i) (stE F z y Ry j))
    (F.sumC z (fun l => cancelTermS F z x y Rx Ry m n l c i j) (2 * g)))

/-- The cancellation matrix update written in row-major order. -/
def cancelStepS (z x y : List Bool) (g Rx Ry m n : ℕ) (c : List Bool) : List Bool :=
  (List.range (m * n)).flatMap fun t => cancelEntryS F z x y g Rx Ry m n c (t / n) (t % n)

/-- The rectangular zero matrix in the field code. -/
def cancelInitS (z : List Bool) (m n : ℕ) : List Bool :=
  (List.range (m * n)).flatMap fun _ => F.zero z

/-- The cancellation matrix from the two representation codes. -/
def cancelRunS (z x y : List Bool) (g Rx Ry m n : ℕ) : List Bool :=
  loopN (fun _ => cancelStepS F z x y g Rx Ry m n) (m * n) (cancelInitS F z m n)

section Spec

variable {F} {z : List Bool} {g Rx Ry m n : ℕ}
  (P : LinRep (F.K z) (Fin g × Bool) (Fin m)) (Q : LinRep (F.K z) (Fin g × Bool) (Fin n))
  (C : Matrix (Fin m) (Fin n) (F.K z)) (hP : m ≤ Rx) (hQ : n ≤ Ry)

include hP in
/-- Left multiplication by a letter matrix agrees with encoded field arithmetic. -/
theorem cancelLeftS_code (l : Fin g × Bool) (i : Fin m) (j : Fin n) :
    cancelLeftS F z (repCode F z g Rx P) Rx m n (letIdx l)
      (F.matEnc z (padRect C) m n) i j = F.enc z ((P.trans l * C) i j) := by
  unfold cancelLeftS
  rw [Matrix.mul_apply]
  refine sumC_fin F z fun k => ?_
  rw [trE_repCode_fin P hP l i k, FieldCode.ent_matEnc k.isLt j.isLt, F.mul_enc,
    padRect, dite_eq_left ⟨k.isLt, j.isLt⟩]

include hP hQ in
private theorem cancelTermS_code (l : Fin g × Bool) (i : Fin m) (j : Fin n) :
    cancelTermS F z (repCode F z g Rx P) (repCode F z g Ry Q) Rx Ry m n (letIdx l)
      (F.matEnc z (padRect C) m n) i j = F.enc z ((P.trans l * C * Q.trans (letterInv l)) i j) := by
  unfold cancelTermS
  rw [Matrix.mul_apply]
  refine sumC_fin F z fun k => ?_
  rw [cancelLeftS_code P C hP l i k, invLetterNum_letIdx,
    trE_repCode_fin Q hQ (letterInv l) k j, F.mul_enc]

include hP hQ in
private theorem cancelEntryS_code (i : Fin m) (j : Fin n) :
    cancelEntryS F z (repCode F z g Rx P) (repCode F z g Ry Q) g Rx Ry m n
      (F.matEnc z (padRect C) m n) i j =
      F.enc z ((vecMulVec P.term Q.start +
        ∑ l, P.trans l * C * Q.trans (letterInv l)) i j) := by
  have ht := sumC_fin F z (v := fun l : Fin (2 * g) =>
    let L := (letterNum g).symm l
    (P.trans L * C * Q.trans (letterInv L)) i j) (c := fun l =>
    cancelTermS F z (repCode F z g Rx P) (repCode F z g Ry Q) Rx Ry m n l
      (F.matEnc z (padRect C) m n) i j) fun l => by
    simpa only [letterNum, Equiv.coe_fn_symm_mk, letIdx_letOf] using
      cancelTermS_code P Q C hP hQ (letOf l l.isLt) i j
  have hs : (∑ l : Fin g × Bool, (P.trans l * C * Q.trans (letterInv l)) i j) =
      ∑ l : Fin (2 * g), (P.trans ((letterNum g).symm l) *
        C * Q.trans (letterInv ((letterNum g).symm l))) i j :=
    Fintype.sum_equiv (letterNum g) _ _ fun l => by rw [Equiv.symm_apply_apply]
  rw [cancelEntryS, ht, ← hs, tmE_repCode_fin P hP i, stE_repCode_fin Q hQ j, F.mul_enc,
    F.addC_enc, fitTo_of_length (F.length_enc _ _), Matrix.add_apply, Matrix.sum_apply,
    vecMulVec_apply]

include hP hQ in
/-- The coded update computes the cancellation matrix entrywise. -/
theorem cancelStepS_code :
    cancelStepS F z (repCode F z g Rx P) (repCode F z g Ry Q) g Rx Ry m n
      (F.matEnc z (padRect C) m n) =
      F.matEnc z (padRect (vecMulVec P.term Q.start +
        ∑ l, P.trans l * C * Q.trans (letterInv l))) m n := by
  unfold cancelStepS FieldCode.matEnc
  refine List.flatMap_congr fun t ht => ?_
  have ht' := List.mem_range.1 ht
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h] at ht'
    · exact h
  have hi : t / n < m := (Nat.div_lt_iff_lt_mul hn).2 ht'
  have hj : t % n < n := Nat.mod_lt _ hn
  rw [padRect, dite_eq_left ⟨hi, hj⟩]
  exact cancelEntryS_code P Q C hP hQ ⟨t / n, hi⟩ ⟨t % n, hj⟩

private theorem cancelInitS_code (m n : ℕ) :
    cancelInitS F z m n = F.matEnc z (padRect (0 : Matrix (Fin m) (Fin n) (F.K z))) m n := by
  unfold cancelInitS FieldCode.matEnc
  refine List.flatMap_congr fun i _ => ?_
  rw [F.zero_eq]
  simp [padRect]

include hP hQ in
/-- The coded iteration gives the cancellation matrix. -/
theorem cancelRunS_code :
    cancelRunS F z (repCode F z g Rx P) (repCode F z g Ry Q) g Rx Ry m n =
      F.matEnc z (padRect (P.cancelMat Q)) m n := by
  rw [cancelRunS, LinRep.cancelMat, Fintype.card_fin, Fintype.card_fin,
    cancelInitS_code (F := F)]
  have h (k : ℕ) : loopN (fun _ => cancelStepS F z (repCode F z g Rx P)
      (repCode F z g Ry Q) g Rx Ry m n) k
      (F.matEnc z (padRect (0 : Matrix (Fin m) (Fin n) (F.K z))) m n) =
      F.matEnc z (padRect (P.cancelIter Q k)) m n := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [loopN_succ, ih, cancelStepS_code P Q _ hP hQ, LinRep.cancelIter]
  exact h (m * n)

end Spec

section Polytime

variable {F} {Z X Y C : List Bool → List Bool} {G Rx Ry M N L I J : List Bool → ℕ}

/-- Left multiplication by a letter matrix is polynomial-time on codes. -/
theorem cancelLeftS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hC : C ∈ FP) (hRx : UnaryFn Rx)
    (hM : UnaryFn M) (hN : UnaryFn N) (hL : UnaryFn L) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => cancelLeftS F (Z q) (X q) (Rx q) (M q) (N q) (L q) (C q) (I q) (J q)) ∈ FP := by
  have hz := mem_FP_comp pairFst_mem_FP hZ
  exact F.sumC_FP hZ hM (F.mul_FP hz
    (trE_FP hz (mem_FP_comp pairFst_mem_FP hX) (hRx.comp pairFst_mem_FP)
      (hL.comp pairFst_mem_FP) (hI.comp pairFst_mem_FP) UnaryFn.idx)
    (F.ent_FP hz (mem_FP_comp pairFst_mem_FP hC) (hN.comp pairFst_mem_FP)
      UnaryFn.idx (hJ.comp pairFst_mem_FP)))

private theorem cancelTermS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP) (hC : C ∈ FP)
    (hRx : UnaryFn Rx) (hRy : UnaryFn Ry) (hM : UnaryFn M) (hN : UnaryFn N)
    (hL : UnaryFn L) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => cancelTermS F (Z q) (X q) (Y q) (Rx q) (Ry q) (M q) (N q) (L q)
      (C q) (I q) (J q)) ∈ FP := by
  have hz := mem_FP_comp pairFst_mem_FP hZ
  have hi := invLetterNum_unary (hL.comp pairFst_mem_FP)
  exact F.sumC_FP hZ hN (F.mul_FP hz
    (cancelLeftS_FP hz (mem_FP_comp pairFst_mem_FP hX) (mem_FP_comp pairFst_mem_FP hC)
      (hRx.comp pairFst_mem_FP) (hM.comp pairFst_mem_FP) (hN.comp pairFst_mem_FP)
      (hL.comp pairFst_mem_FP) (hI.comp pairFst_mem_FP) UnaryFn.idx)
    (trE_FP hz (mem_FP_comp pairFst_mem_FP hY) (hRy.comp pairFst_mem_FP)
      hi UnaryFn.idx (hJ.comp pairFst_mem_FP)))

private theorem cancelEntryS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP) (hC : C ∈ FP)
    (hG : UnaryFn G) (hRx : UnaryFn Rx) (hRy : UnaryFn Ry) (hM : UnaryFn M) (hN : UnaryFn N)
    (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => cancelEntryS F (Z q) (X q) (Y q) (G q) (Rx q) (Ry q) (M q) (N q)
      (C q) (I q) (J q)) ∈ FP := by
  have hz := mem_FP_comp pairFst_mem_FP hZ
  exact fitTo_mem_FP (F.w_unary.comp hZ) (F.addC_FP hZ
    (F.mul_FP hZ (tmE_FP hZ hX hG hRx hI) (stE_FP hZ hY hRy hJ))
    (F.sumC_FP hZ ((UnaryFn.const 2).mul hG)
      (cancelTermS_FP hz (mem_FP_comp pairFst_mem_FP hX) (mem_FP_comp pairFst_mem_FP hY)
        (mem_FP_comp pairFst_mem_FP hC) (hRx.comp pairFst_mem_FP) (hRy.comp pairFst_mem_FP)
        (hM.comp pairFst_mem_FP) (hN.comp pairFst_mem_FP) UnaryFn.idx
        (hI.comp pairFst_mem_FP) (hJ.comp pairFst_mem_FP))))

private theorem cancelStepS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP) (hC : C ∈ FP)
    (hG : UnaryFn G) (hRx : UnaryFn Rx) (hRy : UnaryFn Ry) (hM : UnaryFn M) (hN : UnaryFn N) :
    (fun q => cancelStepS F (Z q) (X q) (Y q) (G q) (Rx q) (Ry q) (M q) (N q) (C q)) ∈ FP := by
  have hn := hN.comp pairFst_mem_FP
  exact flatMap_range_mem_FP' (hM.mul hN)
    (cancelEntryS_FP (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hX)
      (mem_FP_comp pairFst_mem_FP hY) (mem_FP_comp pairFst_mem_FP hC)
      (hG.comp pairFst_mem_FP) (hRx.comp pairFst_mem_FP) (hRy.comp pairFst_mem_FP)
      (hM.comp pairFst_mem_FP) hn (UnaryFn.idx.div hn) (UnaryFn.idx.mod hn))

/-- The cancellation matrix is computed in polynomial time on representation codes. -/
theorem cancelRunS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP)
    (hG : UnaryFn G) (hRx : UnaryFn Rx) (hRy : UnaryFn Ry) (hM : UnaryFn M) (hN : UnaryFn N) :
    (fun q => cancelRunS F (Z q) (X q) (Y q) (G q) (Rx q) (Ry q) (M q) (N q)) ∈ FP := by
  have hmn := hM.mul hN
  exact loopN_mem_FP (step := fun q _ => cancelStepS F (Z q) (X q) (Y q)
    (G q) (Rx q) (Ry q) (M q) (N q))
    (cancelStepS_FP (mem_FP_comp ctx₂_mem_FP hZ) (mem_FP_comp ctx₂_mem_FP hX)
      (mem_FP_comp ctx₂_mem_FP hY) (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
      (hG.comp ctx₂_mem_FP) (hRx.comp ctx₂_mem_FP) (hRy.comp ctx₂_mem_FP)
      (hM.comp ctx₂_mem_FP) (hN.comp ctx₂_mem_FP))
    (flatMap_range_mem_FP' hmn (F.zero_FP' (mem_FP_comp pairFst_mem_FP hZ))) hmn
    (hmn.mul (F.w_unary.comp hZ))
    (fun _ _ _ _ => length_flatMap_range_const _ _ _ fun _ => length_fitTo _ _)
    (fun _ => length_flatMap_range_const _ _ _ fun _ => F.length_zero _)

end Polytime

end CanonFP
end Counting
