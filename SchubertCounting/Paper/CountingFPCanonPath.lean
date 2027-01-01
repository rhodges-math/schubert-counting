module

public import SchubertCounting.Paper.CountingFPCanonArithCode

/-!
# The leading monomial on codes

Read the first nonzero terminal entry and its state word. The inverse monomial has a single
path labelled by the inverse word, with its coefficient inverted.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix

/-- Position of the first nonzero terminal entry of a canonical code. -/
def firstStateS (F : FieldCode) (z : List Bool) (g D : ℕ) (x : List Bool) : ℕ :=
  firstIdx (fun i => F.isZero z (entAt F z x (termOff F z g D) i) = false) (uval x)

/-- The first nonzero terminal slot of a canonical code is the first term's state. -/
theorem firstStateS_code {F : FieldCode} {z : List Bool} {g D : ℕ}
    (X : CanonData (Fin g × Bool) (F.K z)) (hD : X.dim ≤ D) (i : Fin X.dim)
    (hi : firstTerm X.rep.term = some i) :
    firstStateS F z g D (canonCode F z g D X) = i := by
  unfold firstTerm at hi
  split_ifs at hi with h
  cases hi
  rw [firstStateS, uval_canonCode X hD]
  have he (j : ℕ) (hj : j < X.dim) :
      F.isZero z (entAt F z (canonCode F z g D X) (termOff F z g D) j) = false ↔
        X.rep.term ⟨j, hj⟩ ≠ 0 := by
    rw [entAt_term X hD (hj.trans_le hD), padVec, dite_eq_left hj, F.isZero_enc,
      decide_eq_false_iff_not]
  refine firstIdx_eq_of (Fin.isLt _).le (fun j hj hne => ?_) fun _ => ?_
  · exact Fin.find_min (p := fun j => X.rep.term j ≠ 0) h hj
      ((he j (hj.trans (Fin.isLt _))).1 hne)
  · exact (he _ (Fin.isLt _)).2 (Fin.find_spec h)

/-- The state word at a state of the canonical code. -/
theorem wordAt_canonCode {F : FieldCode} {z : List Bool} {g D : ℕ}
    (X : CanonData (Fin g × Bool) (F.K z)) (hD : X.dim ≤ D) (i : Fin X.dim) :
    wordAt g D (canonCode F z g D X) i = wordCode g D (X.words i) := by
  unfold wordAt canonCode
  simp only [List.append_assoc]
  rw [List.drop_left' (length_ucode (by omega)),
    blockOf_append_of_le _ _ _ _ (by
      rw [length_flatMap_range_const _ _ _ fun _ => length_wordCode _ _ _]
      exact Nat.mul_le_mul_right _ (i.isLt.trans_le hD)),
    blockOf_flatMap (fun _ => length_wordCode _ _ _) D i (i.isLt.trans_le hD),
    padWord, dite_eq_left i.isLt]

/-- Canonical state words are shorter than the dimension. -/
theorem canonWord_length_lt {F : FieldCode} {z : List Bool} {g : ℕ}
    {a : Fin g → ℤ} {f : SeriesField (F.K z) (Fin g) a}
    {X : CanonData (Fin g × Bool) (F.K z)} (h : IsCanonOf a X f) (i : Fin X.dim) :
    (X.words i).length < X.dim := by
  change IsFullCanon _ _ _ _ _ _ at h
  have hf : (canonSet ((CentralCoeffs.free (F.K z) a).wordCoeff f) (wordPrec a)).Finite :=
    h.range ▸ Set.finite_range X.words
  have hn : (canonSet ((CentralCoeffs.free (F.K z) a).wordCoeff f) (wordPrec a)).ncard = X.dim := by
    rw [← h.range, Set.ncard_range_of_injective h.injective, Nat.card_fin]
  rw [← hn]
  exact length_lt_ncard_canonSet (hR_wordPrec a) hf (h.range ▸ Set.mem_range_self i)

/-- A single path spelling the inverse of a coded word, with coefficient inverted. -/
def invPathS (F : FieldCode) (z : List Bool) (g D : ℕ) (u c : List Bool) : List Bool :=
  let n := wlenS g D u
  repFromEntries g (D + 1) (n + 1)
    (fun i => if i = 0 then F.one z else F.zero z)
    (fun l i j => if j = i + 1 ∧ j ≤ n ∧ invWordSlot g D u i = l + 1 then F.one z else F.zero z)
    (fun i => if i = n then F.inv z c else F.zero z)

private theorem slotVal_eq_some {g : ℕ} (u : List (Fin g × Bool)) (i : ℕ) (l : Fin g × Bool) :
    slotVal u i = letIdx l + 1 ↔ u[i]? = some l := by
  unfold slotVal
  cases u[i]? with
  | none => simp
  | some a => simp [letIdx_injective.eq_iff]

/-- The inverse monomial code represents the inverse path of the leading monomial. -/
theorem invPathS_code {F : FieldCode} {z : List Bool} {g D : ℕ}
    (u : List (Fin g × Bool)) (hU : u.length ≤ D) (c : F.K z) :
    invPathS F z g D (wordCode g D u) (F.enc z c) =
      repCode F z g (D + 1) (LinRep.gRep u c) := by
  rw [invPathS, wlenS_wordCode u hU]
  unfold LinRep.gRep
  have hlen : (FreeGroup.invRev u).length = u.length := FreeGroup.invRev_length
  rw [← hlen]
  apply repFromEntries_eq
  · intro i _
    by_cases hi : i = 0
    · subst i
      have hp : 0 < (FreeGroup.invRev u).length + 1 := Nat.zero_lt_succ _
      rw [ite_eq_left rfl, F.one_eq, padVec, dite_eq_left hp]
      rfl
    · rw [ite_eq_right hi, F.zero_eq]
      simp [padVec, LinRep.pathRep, LinRep.unitRow, hi]
  · intro l i j hl _ _
    let L := letOf l hl
    have hL : letIdx L = l := letIdx_letOf hl
    rw [invWordSlot_wordCode u hU i, padTrans, dite_eq_left hl]
    by_cases hj : j = i + 1 ∧ j ≤ (FreeGroup.invRev u).length
    · have hi' : i < (FreeGroup.invRev u).length + 1 := by omega
      have hj' : j < (FreeGroup.invRev u).length + 1 := by omega
      rw [padMat, dite_eq_left ⟨hi', hj'⟩]
      change (if j = i + 1 ∧ j ≤ (FreeGroup.invRev u).length ∧
          slotVal (FreeGroup.invRev u) i = l + 1 then F.one z else F.zero z) =
        F.enc z (if j = i + 1 ∧ (FreeGroup.invRev u)[i]? = some L then 1 else 0)
      have he : slotVal (FreeGroup.invRev u) i = l + 1 ↔ (FreeGroup.invRev u)[i]? = some L := by
        simpa only [hL] using slotVal_eq_some (FreeGroup.invRev u) i L
      by_cases ht : (FreeGroup.invRev u)[i]? = some L
      · rw [ite_eq_left ⟨hj.1, hj.2, he.2 ht⟩, ite_eq_left ⟨hj.1, ht⟩, F.one_eq]
      · rw [ite_eq_right (fun h => ht (he.1 h.2.2)), ite_eq_right (fun h => ht h.2), F.zero_eq]
    · rw [ite_eq_right (fun h => hj ⟨h.1, h.2.1⟩), F.zero_eq]
      by_cases h : i < (FreeGroup.invRev u).length + 1 ∧ j < (FreeGroup.invRev u).length + 1
      · rw [padMat, dite_eq_left h]
        change _ = F.enc z (if j = i + 1 ∧ (FreeGroup.invRev u)[i]? = some L then 1 else 0)
        rw [ite_eq_right (fun he => hj ⟨he.1, by omega⟩)]
      · rw [padMat, dite_eq_right h]
  · intro i _
    by_cases hi : i = (FreeGroup.invRev u).length
    · have hp : i < (FreeGroup.invRev u).length + 1 := by omega
      rw [ite_eq_left hi, F.inv_enc, padVec, dite_eq_left hp]
      simp [LinRep.pathRep, LinRep.unitRow, hi]
    · rw [ite_eq_right hi, F.zero_eq]
      by_cases hp : i < (FreeGroup.invRev u).length + 1
      · rw [padVec, dite_eq_left hp]
        change _ = F.enc z (c⁻¹ * (if i = (FreeGroup.invRev u).length then 1 else 0))
        rw [ite_eq_right hi, mul_zero]
      · rw [padVec, dite_eq_right hp]

section Polytime
variable {F : FieldCode} {Z X C : List Bool → List Bool} {G D : List Bool → ℕ}

/-- Selecting the first nonzero terminal slot is polynomial-time. -/
theorem firstStateS_unary (hZ : Z ∈ FP) (hG : UnaryFn G) (hD : UnaryFn D) (hX : X ∈ FP) :
    UnaryFn fun q => firstStateS F (Z q) (G q) (D q) (X q) := by
  have hz := mem_FP_comp pairFst_mem_FP hZ
  have hx := mem_FP_comp pairFst_mem_FP hX
  have hg := hG.comp pairFst_mem_FP
  have hd := hD.comp pairFst_mem_FP
  have ho := termOff_unary (F := F) hz hg hd
  let p (q : List Bool) (i : ℕ) := F.isZero (Z q)
    (entAt F (Z q) (X q) (termOff F (Z q) (G q) (D q)) i) = false
  refine UnaryFn.firstIdx_of_iff (p := p) (uval_unary hX)
    ((FPPred.of_flag (F.isZero_FP hz
      (blockOf_mem_FP (F.w_unary.comp hz) (drop_mem_FP hx ho) UnaryFn.idx))).not)
    fun q j _ => ?_
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate, p, entAt]
  exact Bool.eq_false_iff.symm

/-- Building the inverse path is polynomial-time. -/
theorem invPathS_FP (hZ : Z ∈ FP) (hG : UnaryFn G) (hD : UnaryFn D) (hX : X ∈ FP) (hC : C ∈ FP) :
    (fun q => invPathS F (Z q) (G q) (D q) (X q) (C q)) ∈ FP := by
  have hr := hD.add (UnaryFn.const 1)
  have hR' := hr.comp pairFst_mem_FP
  have hsq := hR'.mul hR'
  have hI := (UnaryFn.idx.mod hsq).div hR'
  have hJ := (UnaryFn.idx.mod hsq).mod hR'
  have hL := (UnaryFn.idx.div hsq).add (UnaryFn.const 1)
  have hz := mem_FP_comp pairFst_mem_FP hZ
  have hg := hG.comp pairFst_mem_FP
  have hd := hD.comp pairFst_mem_FP
  have hx := mem_FP_comp pairFst_mem_FP hX
  have hn := wlenS_unary hg hd hx
  have hzero := F.zero_FP' hz
  have hone := F.one_FP' hz
  have hst := FPPred.ite_mem_FP (FPPred.eq UnaryFn.idx (UnaryFn.const 0)) hone hzero
  have htr := FPPred.ite_mem_FP ((FPPred.eq hJ (hI.add (UnaryFn.const 1))).and
    ((FPPred.le hJ hn).and (FPPred.eq (invWordSlot_unary hg hd hx hI) hL))) hone hzero
  have htm := FPPred.ite_mem_FP (FPPred.eq UnaryFn.idx hn)
    (F.inv_FP hz (mem_FP_comp pairFst_mem_FP hC)) hzero
  unfold invPathS
  exact repFromEntries_FP hG hr ((wlenS_unary hG hD hX).add (UnaryFn.const 1)) hst htr htm

end Polytime

end CanonFP
end Counting
