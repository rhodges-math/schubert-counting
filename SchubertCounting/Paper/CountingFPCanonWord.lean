module

public import SchubertCounting.Paper.CountingFPSkewOps

/-!
# Codes of words and of lists of words

The full canonical form is computed on strings. A word of length at most `D` in the
`2g` signed letters is stored in `D` slots (`Counting.SkewFP.wordCode`): slot `t` holds `0` past
the end of the word and `letIdx ℓ + 1` for the letter `ℓ` at position `t`, in unary of width
`2g + 1`. A list of at most `D` such words is stored as its length in unary followed by `D` word
codes (`Counting.CanonFP.listCode`), as in the code of a full canonical form.

On these codes: the slot values (`Counting.CanonFP.slotS`), the length of a word
(`Counting.CanonFP.wlenS`), appending a letter (`Counting.CanonFP.appS`) and reading a word of a
list (`Counting.CanonFP.wordAt`) are polynomial-time and compute the corresponding operations on
words.
-/

@[expose] public section

namespace Counting

namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP

/-- The index of the letter of an index `l < 2g` is `l`. -/
theorem letIdx_letOf {g l : ℕ} (hl : l < 2 * g) : letIdx (letOf (g := g) l hl) = l := by
  unfold letIdx letOf
  by_cases h : l % 2 = 0 <;> simp [h] <;> omega

/-- The slot value of a word at position `t`: `0` past its end, `letIdx ℓ + 1` at a letter. -/
def slotVal {g : ℕ} (w : List (Fin g × Bool)) (t : ℕ) : ℕ :=
  w[t]?.elim 0 fun ℓ => letIdx ℓ + 1

/-- Slot values are at most `2g`. -/
theorem slotVal_le {g : ℕ} (w : List (Fin g × Bool)) (t : ℕ) : slotVal w t ≤ 2 * g + 1 := by
  unfold slotVal
  cases w[t]? with
  | none => simp
  | some ℓ => have := letIdx_lt ℓ; simp; omega

/-- The value stored in slot `t` of a word code. -/
def slotS (g : ℕ) (c : List Bool) (t : ℕ) : ℕ := uval (blockOf (2 * g + 1) c t)

/-- The code of the empty word. -/
def emptyW (g D : ℕ) : List Bool := (List.range D).flatMap fun _ => ucode (2 * g + 1) 0

/-- The code of the empty word is `wordCode` of `[]`. -/
theorem emptyW_eq (g D : ℕ) : emptyW g D = wordCode g D [] := by
  unfold emptyW wordCode
  simp

/-- **Reading a slot of a word code.** -/
theorem slotS_wordCode {g D t : ℕ} (w : List (Fin g × Bool)) (ht : t < D) :
    slotS g (wordCode g D w) t = slotVal w t := by
  unfold slotS
  rw [show wordCode g D w = (List.range D).flatMap fun t => ucode (2 * g + 1) (slotVal w t)
    from rfl, blockOf_flatMap (fun t => length_ucode (slotVal_le w t)) D t ht]
  exact uval_ucode _ _

/-- The length of a word read from its code: the first empty slot. -/
def wlenS (g D : ℕ) (c : List Bool) : ℕ := firstIdx (fun t => slotS g c t = 0) D

/-- **The length of a word on codes.** -/
theorem wlenS_wordCode {g D : ℕ} (w : List (Fin g × Bool)) (hw : w.length ≤ D) :
    wlenS g D (wordCode g D w) = w.length := by
  refine firstIdx_eq_of hw (fun k hk => ?_) fun h => ?_
  · rw [slotS_wordCode w (by omega), slotVal, List.getElem?_eq_getElem hk]
    simp
  · rw [slotS_wordCode w h, slotVal, List.getElem?_eq_none le_rfl]
    rfl

/-- Appending the letter of index `l` to a word code. -/
def appS (g D : ℕ) (c : List Bool) (l : ℕ) : List Bool :=
  (List.range D).flatMap fun t =>
    if t = wlenS g D c then ucode (2 * g + 1) (l + 1) else blockOf (2 * g + 1) c t

/-- **Appending a letter on codes.** -/
theorem appS_wordCode {g D l : ℕ} (w : List (Fin g × Bool)) (hw : w.length < D)
    (hl : l < 2 * g) : appS g D (wordCode g D w) l = wordCode g D (w ++ [letOf l hl]) := by
  unfold appS
  rw [wlenS_wordCode w hw.le]
  conv_rhs => unfold wordCode
  refine List.flatMap_congr fun t ht => ?_
  have htD := List.mem_range.1 ht
  split_ifs with h
  · subst h
    simp [letIdx_letOf]
  · have e := slotS_wordCode (D := D) w htD
    unfold slotS at e
    have hlen : (blockOf (2 * g + 1) (wordCode g D w) t).length = 2 * g + 1 := length_blockOf _ _ _
    have hb : blockOf (2 * g + 1) (wordCode g D w) t = ucode (2 * g + 1) (slotVal w t) := by
      unfold wordCode
      exact blockOf_flatMap (fun t => length_ucode (slotVal_le w t)) D t htD
    rw [hb]
    congr 1
    unfold slotVal
    rcases Nat.lt_or_ge t w.length with h1 | h1
    · rw [List.getElem?_append_left h1]
    · rw [List.getElem?_eq_none h1, List.getElem?_eq_none (by simp; omega)]

/-- The length of a word code. -/
theorem length_wordCode' (g D : ℕ) (w : List (Fin g × Bool)) :
    (wordCode g D w).length = D * (2 * g + 1) := length_wordCode g D w

/-! ### Lists of words -/

/-- **The code of a list of at most `D` words**: its length in unary, then `D` word codes. -/
def listCode (g D : ℕ) (L : List (List (Fin g × Bool))) : List Bool :=
  ucode (D + 1) L.length ++ (List.range D).flatMap fun i => wordCode g D (L.getD i [])

/-- Word `i` of a list code. -/
def wordAt (g D : ℕ) (s : List Bool) (i : ℕ) : List Bool :=
  blockOf (D * (2 * g + 1)) (s.drop (D + 1)) i

/-- The length of a list code. -/
theorem length_listCode {g D : ℕ} (L : List (List (Fin g × Bool))) (hL : L.length ≤ D) :
    (listCode g D L).length = D + 1 + D * (D * (2 * g + 1)) := by
  unfold listCode
  rw [List.length_append, length_ucode (by omega),
    length_flatMap_range_const _ _ _ fun _ => length_wordCode _ _ _]

/-- **Reading the length of a list code.** -/
theorem uval_listCode {g D : ℕ} (L : List (List (Fin g × Bool))) (hL : L.length ≤ D) :
    uval (listCode g D L) = L.length :=
  uval_ucode_append (by omega) _

/-- **Reading a word of a list code.** -/
theorem wordAt_listCode {g D i : ℕ} (L : List (List (Fin g × Bool))) (hL : L.length ≤ D)
    (hi : i < D) : wordAt g D (listCode g D L) i = wordCode g D (L.getD i []) := by
  unfold wordAt listCode
  rw [List.drop_left' (length_ucode (by omega))]
  exact blockOf_flatMap (fun _ => length_wordCode _ _ _) D i hi

/-! ### Polynomial time -/

variable {G Dd T L : List Bool → ℕ} {X : List Bool → List Bool}

/-- Reading a slot is a polynomial-time number. -/
theorem slotS_unary (hG : UnaryFn G) (hX : X ∈ FP) (hT : UnaryFn T) :
    UnaryFn fun q => slotS (G q) (X q) (T q) :=
  uval_unary (blockOf_mem_FP (((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)) hX hT)

/-- The length of a word on codes is a polynomial-time number. -/
theorem wlenS_unary (hG : UnaryFn G) (hD : UnaryFn Dd) (hX : X ∈ FP) :
    UnaryFn fun q => wlenS (G q) (Dd q) (X q) :=
  UnaryFn.firstIdx_of_iff hD (FPPred.eq (slotS_unary (hG.comp pairFst_mem_FP)
    (mem_FP_comp pairFst_mem_FP hX) UnaryFn.idx) (UnaryFn.const 0)) fun q j _ => by
    simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The code of the empty word is polynomial-time. -/
theorem emptyW_FP (hG : UnaryFn G) (hD : UnaryFn Dd) : (fun q => emptyW (G q) (Dd q)) ∈ FP :=
  flatMap_range_mem_FP' hD (ucode_FP ((((UnaryFn.const 2).mul (hG.comp pairFst_mem_FP)).add
    (UnaryFn.const 1))) (UnaryFn.const 0))

/-- Appending a letter on codes is polynomial-time. -/
theorem appS_FP (hG : UnaryFn G) (hD : UnaryFn Dd) (hX : X ∈ FP) (hL : UnaryFn L) :
    (fun q => appS (G q) (Dd q) (X q) (L q)) ∈ FP := by
  have hG' := hG.comp pairFst_mem_FP
  have hw : UnaryFn fun y => 2 * G (pairFst y) + 1 :=
    ((UnaryFn.const 2).mul hG').add (UnaryFn.const 1)
  exact flatMap_range_mem_FP' hD (FPPred.ite_mem_FP (FPPred.eq UnaryFn.idx
    (wlenS_unary hG' (hD.comp pairFst_mem_FP) (mem_FP_comp pairFst_mem_FP hX)))
    (ucode_FP hw ((hL.comp pairFst_mem_FP).add (UnaryFn.const 1)))
    (blockOf_mem_FP hw (mem_FP_comp pairFst_mem_FP hX) UnaryFn.idx))

/-- Reading a word of a list code is polynomial-time. -/
theorem wordAt_FP (hG : UnaryFn G) (hD : UnaryFn Dd) (hX : X ∈ FP) (hT : UnaryFn T) :
    (fun q => wordAt (G q) (Dd q) (X q) (T q)) ∈ FP :=
  blockOf_mem_FP (hD.mul (((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)))
    (drop_mem_FP hX (hD.add (UnaryFn.const 1))) hT

end CanonFP

end Counting
