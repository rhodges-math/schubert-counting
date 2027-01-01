module

public import SchubertCounting.Paper.CountingFPCanonWord

/-!
# Quotients and dictionary comparison on word codes

The quotient is written by reversing the first word, inverting its letters, and appending the
second word. For words of the same length, dictionary comparison is the comparison of their
letter numbers at the first differing slot.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP

/-- Swapping the sign of a letter in a slot numbered from one. -/
def invSlot (s : ℕ) : ℕ := if s % 2 = 0 then s - 1 else s + 1

/-- The slot for a letter with swapped sign. -/
theorem invSlot_letIdx {g : ℕ} (ℓ : Fin g × Bool) :
    invSlot (letIdx ℓ + 1) = letIdx (letterInv ℓ) + 1 := by
  rcases ℓ with ⟨i, _ | _⟩ <;> simp [invSlot, letIdx, letterInv]
  omega

private theorem slotVal_invRev {g : ℕ} (u : List (Fin g × Bool)) {t : ℕ}
    (ht : t < u.length) :
    slotVal (FreeGroup.invRev u) t = invSlot (slotVal u (u.length - 1 - t)) := by
  have hi : u.length - 1 - t < u.length := by omega
  unfold slotVal FreeGroup.invRev
  rw [List.getElem?_reverse (by simpa using ht), List.length_map, List.getElem?_map]
  rw [List.getElem?_eq_getElem hi]
  exact (invSlot_letIdx u[u.length - 1 - t]).symm

/-- Slot `t` in the inverse word, or zero after its end. -/
def invWordSlot (g D : ℕ) (c : List Bool) (t : ℕ) : ℕ :=
  if t < wlenS g D c then invSlot (slotS g c (wlenS g D c - 1 - t)) else 0

/-- The slots of the inverse word are read in reverse order with swapped signs. -/
theorem invWordSlot_wordCode {g D : ℕ} (u : List (Fin g × Bool)) (hu : u.length ≤ D) (t : ℕ) :
    invWordSlot g D (wordCode g D u) t = slotVal (FreeGroup.invRev u) t := by
  unfold invWordSlot
  rw [wlenS_wordCode u hu]
  split_ifs with ht
  · rw [slotS_wordCode u (by omega), slotVal_invRev u ht]
  · rw [slotVal, List.getElem?_eq_none (by simpa using Nat.le_of_not_gt ht)]
    rfl

/-- The quotient word `u⁻¹ v` at width `2D`. -/
def quotW (g D : ℕ) (u v : List Bool) : List Bool :=
  (List.range (2 * D)).flatMap fun t => ucode (2 * g + 1)
    (if t < wlenS g D u then invWordSlot g D u t
      else if t - wlenS g D u < wlenS g D v then slotS g v (t - wlenS g D u) else 0)

/-- The quotient code spells the inverse followed by the second word. -/
theorem quotW_wordCode {g D : ℕ} (u v : List (Fin g × Bool))
    (hu : u.length ≤ D) (hv : v.length ≤ D) :
    quotW g D (wordCode g D u) (wordCode g D v) =
      wordCode g (2 * D) (FreeGroup.invRev u ++ v) := by
  unfold quotW
  rw [wlenS_wordCode u hu, wlenS_wordCode v hv]
  refine List.flatMap_congr fun t _ => ?_
  congr 1
  split_ifs with ht ht'
  · rw [invWordSlot_wordCode u hu]
    unfold slotVal
    rw [List.getElem?_append_left (by simpa using ht)]
  · rw [slotS_wordCode v (by omega)]
    unfold slotVal
    rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt ht), FreeGroup.invRev_length]
  · change 0 = slotVal (FreeGroup.invRev u ++ v) t
    rw [slotVal, List.getElem?_eq_none (by
      simp only [List.length_append, FreeGroup.invRev_length]
      omega)]
    rfl

section Polytime
variable {G D I : List Bool → ℕ} {U V : List Bool → List Bool}

/-- Reading a slot of the inverse word is polynomial-time. -/
theorem invWordSlot_unary (hG : UnaryFn G) (hD : UnaryFn D) (hU : U ∈ FP) (hI : UnaryFn I) :
    UnaryFn fun q => invWordSlot (G q) (D q) (U q) (I q) := by
  have hl := wlenS_unary hG hD hU
  have hslot := slotS_unary hG hU ((hl.sub (UnaryFn.const 1)).sub hI)
  have hinv := UnaryFn.ite (FPPred.eq (hslot.mod (UnaryFn.const 2)) (UnaryFn.const 0))
    (hslot.sub (UnaryFn.const 1)) (hslot.add (UnaryFn.const 1))
  exact UnaryFn.ite (FPPred.lt hI hl) hinv (UnaryFn.const 0)

/-- Forming the quotient word is polynomial-time. -/
theorem quotW_FP (hG : UnaryFn G) (hD : UnaryFn D) (hU : U ∈ FP) (hV : V ∈ FP) :
    (fun q => quotW (G q) (D q) (U q) (V q)) ∈ FP := by
  have hG' := hG.comp pairFst_mem_FP
  have hD' := hD.comp pairFst_mem_FP
  have hU' := mem_FP_comp pairFst_mem_FP hU
  have hV' := mem_FP_comp pairFst_mem_FP hV
  have hu := wlenS_unary hG' hD' hU'
  have hv := wlenS_unary hG' hD' hV'
  have hT := UnaryFn.idx.sub hu
  exact flatMap_range_mem_FP' ((UnaryFn.const 2).mul hD)
    (ucode_FP (((UnaryFn.const 2).mul hG').add (UnaryFn.const 1))
      (UnaryFn.ite (FPPred.lt UnaryFn.idx hu) (invWordSlot_unary hG' hD' hU' UnaryFn.idx)
        (UnaryFn.ite (FPPred.lt hT hv) (slotS_unary hG' hV' hT) (UnaryFn.const 0))))

end Polytime

/-- Letter numbers respect the order of the signed alphabet. -/
theorem letIdx_lt_iff {g : ℕ} (a b : Fin g × Bool) : letIdx a < letIdx b ↔ letterLt a b := by
  have hb (x y : Bool) : (!x) < (!y) ↔ x = true ∧ y = false := by
    cases x <;> cases y <;> decide
  rw [letterLt, Prod.Lex.toLex_lt_toLex, hb, Fin.lt_def, Fin.ext_iff]
  obtain ⟨i, _ | _⟩ := a
  all_goals obtain ⟨j, _ | _⟩ := b
  all_goals simp [letIdx]
  all_goals omega

/-- The signed letter numbers distinguish the letters. -/
theorem letIdx_injective {g : ℕ} : Function.Injective (letIdx (g := g)) := by
  intro a b h
  rcases trichotomous_of letterLt a b with hlt | he | hgt
  · exact absurd h ((letIdx_lt_iff _ _).2 hlt).ne
  · exact he
  · exact absurd h.symm ((letIdx_lt_iff _ _).2 hgt).ne

/-- First different letter number at a position within the first word. -/
def firstDiffW (g D : ℕ) (u v : List Bool) : ℕ :=
  firstIdx (fun t => slotS g u t ≠ slotS g v t) (wlenS g D u)

/-- Strict dictionary comparison of words of equal length. -/
def dictB (g D : ℕ) (u v : List Bool) : Bool :=
  let t := firstDiffW g D u v
  decide (t < wlenS g D u ∧ slotS g u t < slotS g v t)

/-- Dictionary comparison agrees with lexicographic order for equal lengths. -/
theorem dictB_wordCode {g D : ℕ} (u v : List (Fin g × Bool))
    (hu : u.length ≤ D) (hlen : u.length = v.length) :
    dictB g D (wordCode g D u) (wordCode g D v) = true ↔ List.Lex letterLt u v := by
  let cu := wordCode g D u
  let cv := wordCode g D v
  let t := firstIdx (fun i => slotS g cu i ≠ slotS g cv i) u.length
  have hs (i : ℕ) (hi : i < u.length) :
      slotS g cu i = letIdx u[i] + 1 ∧ slotS g cv i = letIdx (v.get ⟨i, hlen ▸ hi⟩) + 1 := by
    have hv : i < v.length := hlen ▸ hi
    constructor
    · rw [slotS_wordCode u (hi.trans_le hu), slotVal, List.getElem?_eq_getElem hi]
      rfl
    · rw [slotS_wordCode v (hi.trans_le hu), slotVal, List.getElem?_eq_getElem hv]
      rfl
  have hlex : List.lex u v (fun a b => decide (letterLt a b)) = true ↔
      List.Lex letterLt u v := by
    rw [List.lex_eq_true_iff_lex]
    simp only [decide_eq_true_eq]
  rw [dictB, decide_eq_true_eq, firstDiffW, wlenS_wordCode u hu, ← hlex,
    List.lex_eq_true_iff_exists]
  simp only [beq_iff_eq, decide_eq_true_eq]
  change (t < u.length ∧ slotS g cu t < slotS g cv t) ↔ _
  constructor
  · rintro ⟨ht, hlt⟩
    refine Or.inr ⟨t, ht, hlen ▸ ht, ?_, ?_⟩
    · intro j hj
      have h : slotS g cu j = slotS g cv j := not_ne_iff.mp
        (not_of_lt_firstIdx (p := fun j => slotS g cu j ≠ slotS g cv j) (n := u.length) hj)
      rw [(hs j (hj.trans ht)).1, (hs j (hj.trans ht)).2] at h
      exact letIdx_injective (Nat.add_right_cancel h)
    · rw [(hs t ht).1, (hs t ht).2] at hlt
      exact (letIdx_lt_iff _ _).1 (Nat.lt_of_add_lt_add_right hlt)
  · rintro (⟨-, hlt⟩ | ⟨i, hi, _, hprev, hlt⟩)
    · omega
    · have hslt : slotS g cu i < slotS g cv i := by
        rw [(hs i hi).1, (hs i hi).2]
        exact Nat.add_lt_add_right ((letIdx_lt_iff _ _).2 hlt) 1
      have ht : t = i := firstIdx_eq_of hi.le (fun j hj => by
        rw [(hs j (hj.trans hi)).1, (hs j (hj.trans hi)).2]
        exact not_ne_iff.mpr (congrArg (fun a => letIdx a + 1) (hprev j hj)))
        fun _ => hslt.ne
      simpa only [ht] using And.intro hi hslt

/-- For equal products, compare words by decreasing length and then dictionary order. -/
def wordTieB (g D : ℕ) (u v : List Bool) : Bool :=
  decide (wlenS g D v < wlenS g D u) ||
    (decide (wlenS g D u = wlenS g D v) && dictB g D u v)

/-- The length and dictionary tie breaker on word codes. -/
theorem wordTieB_wordCode {g D : ℕ} (u v : List (Fin g × Bool))
    (hu : u.length ≤ D) (hv : v.length ≤ D) :
    wordTieB g D (wordCode g D u) (wordCode g D v) = true ↔
      v.length < u.length ∨ u.length = v.length ∧ List.Lex letterLt u v := by
  simp only [wordTieB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    wlenS_wordCode u hu, wlenS_wordCode v hv]
  apply or_congr_right
  exact and_congr_right fun h => dictB_wordCode u v hu h

section TieTime
variable {G D : List Bool → ℕ} {U V : List Bool → List Bool}

private theorem firstDiffW_unary (hG : UnaryFn G) (hD : UnaryFn D) (hU : U ∈ FP) (hV : V ∈ FP) :
    UnaryFn fun q => firstDiffW (G q) (D q) (U q) (V q) := by
  have hG' := hG.comp pairFst_mem_FP
  have hU' := mem_FP_comp pairFst_mem_FP hU
  have hV' := mem_FP_comp pairFst_mem_FP hV
  refine UnaryFn.firstIdx_of_iff (wlenS_unary hG hD hU)
    (FPPred.eq (slotS_unary hG' hU' UnaryFn.idx) (slotS_unary hG' hV' UnaryFn.idx)).not ?_
  intro q j _
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The tie breaker is polynomial-time. -/
theorem wordTieB_FP (hG : UnaryFn G) (hD : UnaryFn D) (hU : U ∈ FP) (hV : V ∈ FP) :
    FPPred fun q => wordTieB (G q) (D q) (U q) (V q) = true := by
  have hu := wlenS_unary hG hD hU
  have hv := wlenS_unary hG hD hV
  have ht := firstDiffW_unary hG hD hU hV
  exact ((FPPred.lt hv hu).or ((FPPred.eq hu hv).and
    ((FPPred.lt ht hu).and (FPPred.lt (slotS_unary hG hU ht) (slotS_unary hG hV ht))))).of_iff
    fun q => by simp [wordTieB, dictB]

end TieTime

end CanonFP
end Counting
