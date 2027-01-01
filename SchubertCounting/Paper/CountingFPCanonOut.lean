module

public import SchubertCounting.Paper.CountingFPCanonSort
public import SchubertCounting.Paper.CountingFPCanonCoord

/-!
# The full canonical representation on codes

From the list code of the canonical words, the full canonical representation is
written as a code (`Counting.CanonFP.outS`): the number of words, the words sorted by the order,
the coordinates of the derivatives at the empty word and at the words followed by a letter
(computed by `FPLinearAlgebra.FieldCode.solveS`), and the values at the words. On the list code
of words `T` it is the code of the representation `Counting.CanonFP.canonX` built from the
sorted words (`Counting.CanonFP.outS_listCode`).
-/

@[expose] public section

namespace Counting

namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix

/-- Slot `j` of the sorted words of a list code. -/
def slotW (cmp : WordCmp) (g D : ℕ) (c : List Bool) (j : ℕ) : List Bool :=
  wordAt g D c (sIdxB (ltS cmp g D c) (uval c) j)

variable (F : FieldCode)

/-- The code of the matrix whose columns are the vectors of the sorted words. -/
def bMatS (z s : List Bool) (cmp : WordCmp) (g R D : ℕ) (c : List Bool) : List Bool :=
  (List.range (R * uval c)).flatMap fun u =>
    blockOf (F.w z) (vecS F z s g R D (slotW cmp g D c (u % uval c))) (u / uval c)

/-- The coordinates of the word code `y` in the sorted words. -/
def coordS (z s : List Bool) (cmp : WordCmp) (g R D : ℕ) (c y : List Bool) : List Bool :=
  (F.solveS z R (uval c) (bMatS F z s cmp g R D c) (vecS F z s g R D y)).drop 1

/-- The code of the start row: the coordinates of the empty word. -/
def startS (z s : List Bool) (cmp : WordCmp) (g R D : ℕ) (c : List Bool) : List Bool :=
  (List.range D).flatMap fun j =>
    if j < uval c then blockOf (F.w z) (coordS F z s cmp g R D c (emptyW g D)) j else F.zero z

/-- The code of the transitions: row `i` of the letter of index `l` is the coordinates of word
`i` followed by the letter. -/
def transS (z s : List Bool) (cmp : WordCmp) (g R D : ℕ) (c : List Bool) : List Bool :=
  (List.range (2 * g * (D * D))).flatMap fun u =>
    if u % (D * D) / D < uval c ∧ u % (D * D) % D < uval c then
      blockOf (F.w z) (coordS F z s cmp g R D c
        (appS g D (slotW cmp g D c (u % (D * D) / D)) (u / (D * D)))) (u % (D * D) % D)
    else F.zero z

/-- The code of the terminal column: the values at the sorted words. -/
def termS (z s : List Bool) (cmp : WordCmp) (g R D : ℕ) (c : List Bool) : List Bool :=
  (List.range D).flatMap fun j =>
    if j < uval c then F.sumC z (fun k => F.mul z
      (blockOf (F.w z) (rowS F z s g R D (slotW cmp g D c j)) k) (tmE F z s g R k)) R
    else F.zero z

/-- **The code of the full canonical representation** from the list code `c` of its words. -/
def outS (z s : List Bool) (cmp : WordCmp) (g R D : ℕ) (c : List Bool) : List Bool :=
  ucode (D + 1) (uval c) ++ wordsS cmp g D c ++ startS F z s cmp g R D c ++
    transS F z s cmp g R D c ++ termS F z s cmp g R D c

variable {F}

/-- The words of `T`, sorted. -/
def sortW {g : ℕ} (cmp : WordCmp) (D : ℕ) (T : List (List (Fin g × Bool))) :
    Fin T.length → List (Fin g × Bool) :=
  fun j => T.getD (sIdxB (ltS cmp g D (listCode g D T)) T.length j) []

/-- The full canonical representation built from sorted words `p`: coordinates of the
derivatives and values at the words. -/
def canonX {K : Type} [Field K] [DecidableEq K] {g R n : ℕ} (P : LinRep K (Fin g × Bool) (Fin R))
    (p : Fin n → List (Fin g × Bool)) : CanonData (Fin g × Bool) K where
  dim := n
  words := p
  rep :=
    { start := fun i => coordW P p [] i
      trans := fun ℓ => Matrix.of fun i j => coordW P p (p i ++ [ℓ]) j
      term := fun j => P.eval (p j) }

section Spec

variable {z : List Bool} {g R d D : ℕ} (Rp : LinRep (F.K z) (Fin g × Bool) (Fin d))
  {cmp : WordCmp} {T : List (List (Fin g × Bool))}

/-- The slots of a list code hold the sorted words. -/
theorem slotW_listCode (hT : T.length ≤ D) (hord : IsOrderB (ltS cmp g D (listCode g D T)) T.length)
    {j : ℕ} (hj : j < T.length) :
    slotW cmp g D (listCode g D T) j = wordCode g D (pN (sortW cmp D T) j) := by
  have hs := (sIdxB_spec hord hj).1
  rw [slotW, uval_listCode T hT, wordAt_listCode T hT (by omega)]
  simp [pN, hj, sortW]

/-- The length of a numbered sorted word. -/
theorem length_pN (hlenp : ∀ i, (sortW cmp D T i).length < D) (t : ℕ) :
    (pN (sortW cmp D T) t).length ≤ D := by
  unfold pN
  split_ifs with h
  · exact (hlenp _).le
  · simp

variable (hd : d ≤ R) (hT : T.length ≤ D)
  (hord : IsOrderB (ltS cmp g D (listCode g D T)) T.length)
  (hlenp : ∀ i, (sortW cmp D T i).length < D)
include hd hT hord hlenp

/-- The basis matrix on codes. -/
theorem bMatS_eq : bMatS F z (repCode F z g R Rp) cmp g R D (listCode g D T) =
    F.matEnc z (basisMat (padRep R Rp) (sortW cmp D T)) R T.length := by
  unfold bMatS
  rw [uval_listCode T hT]
  conv_rhs => unfold FieldCode.matEnc
  refine List.flatMap_congr fun u hu => ?_
  have hu' := List.mem_range.1 hu
  have hn : 0 < T.length := by
    rcases Nat.eq_zero_or_pos T.length with h | h
    · rw [h] at hu'; simp at hu'
    · exact h
  have ht := Nat.mod_lt u hn
  have ha : u / T.length < R := (Nat.div_lt_iff_lt_mul hn).2 hu'
  rw [slotW_listCode hT hord ht, vecS_wordCode Rp hd _ (length_pN hlenp _), F.blockOf_vecEnc z _ ha]
  simp only [basisMat, ht, ↓reduceIte]
  rfl

/-- **Coordinates on codes.** -/
theorem coordS_wordCode (w : List (Fin g × Bool)) (hw : w.length ≤ D) :
    coordS F z (repCode F z g R Rp) cmp g R D (listCode g D T) (wordCode g D w) =
      F.vecEnc z (coordW (padRep R Rp) (sortW cmp D T) w) T.length := by
  unfold coordS
  rw [bMatS_eq Rp hd hT hord hlenp, uval_listCode T hT, vecS_wordCode Rp hd w hw]
  rw [FieldCode.solveS_enc, List.singleton_append, List.drop_succ_cons, List.drop_zero]
  rfl

omit hd hlenp in
/-- The sorted words on codes. -/
theorem wordsS_listCode : wordsS cmp g D (listCode g D T) =
    (List.range D).flatMap fun i => wordCode g D (padWord (sortW cmp D T) i) := by
  unfold wordsS
  refine List.flatMap_congr fun j _ => ?_
  rw [uval_listCode T hT]
  split_ifs with h
  · rw [show wordAt g D (listCode g D T) (sIdxB (ltS cmp g D (listCode g D T)) T.length j) =
      slotW cmp g D (listCode g D T) j by rw [slotW, uval_listCode T hT],
      slotW_listCode hT hord h]
    simp [padWord, pN, h]
  · simp [padWord, h, emptyW_eq]

/-- The start row on codes. -/
theorem startS_listCode : startS F z (repCode F z g R Rp) cmp g R D (listCode g D T) =
    F.vecEnc z (padVec (canonX (padRep R Rp) (sortW cmp D T)).rep.start) D := by
  unfold startS
  conv_rhs => unfold FieldCode.vecEnc
  refine List.flatMap_congr fun j _ => ?_
  rw [uval_listCode T hT]
  split_ifs with h
  · rw [emptyW_eq, coordS_wordCode Rp hd hT hord hlenp [] (by simp), F.blockOf_vecEnc z _ h]
    simp [padVec, h, canonX]
  · rw [F.zero_eq]
    simp [padVec, canonX, h]

/-- The transitions on codes. -/
theorem transS_listCode : transS F z (repCode F z g R Rp) cmp g R D (listCode g D T) =
    transCode F z g D (padTrans (canonX (padRep R Rp) (sortW cmp D T)).rep.trans) := by
  unfold transS transCode
  refine List.flatMap_congr fun u hu => ?_
  have hu' := List.mem_range.1 hu
  have hDD : 0 < D * D := by
    rcases Nat.eq_zero_or_pos (D * D) with h | h
    · rw [h] at hu'; simp at hu'
    · exact h
  have hl : u / (D * D) < 2 * g := (Nat.div_lt_iff_lt_mul hDD).2 hu'
  rw [uval_listCode T hT]
  split_ifs with h
  · have hw : (pN (sortW cmp D T) (u % (D * D) / D)).length < D := by
      simp only [pN, h.1, ↓reduceDIte]; exact hlenp _
    rw [slotW_listCode hT hord h.1, appS_wordCode _ hw hl,
      coordS_wordCode Rp hd hT hord hlenp _ (by simp; omega), F.blockOf_vecEnc z _ h.2]
    have h2 : u % D < T.length := by have := h.2; rwa [Nat.mod_mul_left_mod] at this
    simp [padTrans, hl, padMat, h.1, h2, canonX, pN]
  · rw [F.zero_eq]
    simp only [padTrans, hl, ↓reduceDIte, padMat, canonX]
    have key : ∀ (c : Prop) [Decidable c] (x : c → F.K z), ¬c → (if hc : c then x hc else 0) = 0 :=
      fun _ _ _ hc => dite_eq_right hc
    exact (congrArg (F.enc z) (key _ _ h)).symm

/-- The terminal column on codes. -/
theorem termS_listCode : termS F z (repCode F z g R Rp) cmp g R D (listCode g D T) =
    F.vecEnc z (padVec (canonX (padRep R Rp) (sortW cmp D T)).rep.term) D := by
  unfold termS
  conv_rhs => unfold FieldCode.vecEnc
  refine List.flatMap_congr fun j _ => ?_
  rw [uval_listCode T hT]
  split_ifs with h
  · set w := pN (sortW cmp D T) j
    rw [F.sumC_enc z (h := fun k => padVec ((padRep R Rp).start ᵥ* (padRep R Rp).mat w) k *
      padVec Rp.term k) fun k hk => by
        rw [slotW_listCode hT hord h, rowS_wordCode Rp hd _ (length_pN hlenp _),
          F.blockOf_vecEnc z _ hk, tmE_repCode Rp hd hk, F.mul_enc]]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun k => padVec ((padRep R Rp).start ᵥ*
      (padRep R Rp).mat w) k * padVec Rp.term k) R]
    have hw : w = sortW cmp D T ⟨j, h⟩ := by simp [w, pN, h]
    simp only [padVec, h, ↓reduceDIte, canonX, Fin.is_lt, Fin.eta]
    rw [LinRep.eval, dotProduct_mulVec, dotProduct, hw]
    rfl
  · rw [F.zero_eq]
    simp [padVec, canonX, h]

/-- **The full canonical representation on codes**: on the list code of words `T`, the output
is the code of the representation built from the sorted words. -/
theorem outS_listCode : outS F z (repCode F z g R Rp) cmp g R D (listCode g D T) =
    canonCode F z g D (canonX (padRep R Rp) (sortW cmp D T)) := by
  unfold outS canonCode
  rw [uval_listCode T hT, wordsS_listCode hT hord, startS_listCode Rp hd hT hord hlenp,
    transS_listCode Rp hd hT hord hlenp, termS_listCode Rp hd hT hord hlenp]
  rfl

end Spec

end CanonFP

end Counting
