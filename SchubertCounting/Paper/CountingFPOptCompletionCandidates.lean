module

public import SchubertCounting.Paper.CountingCompletionAlgo
public import SchubertCounting.Paper.CountingFPCanonSort

/-!
# Candidate words for the two scans of the completion

A candidate is empty or obtained by adding one letter to an old word. Suffix selection
adds the letter at the beginning. Prefix retention adds it at the end.
-/

@[expose] public section

namespace Counting.OptFP

open SkewFields CanonFP FPLinearAlgebra LinearProgramming Complexity SkewFP

/-- A letter prepended to a fixed-width word. -/
def prependWordS (g D : ℕ) (c : List Bool) (l : ℕ) : List Bool :=
  (List.range D).flatMap fun i =>
    if i = 0 then ucode (2 * g + 1) (l + 1) else blockOf (2 * g + 1) c (i - 1)

/-- Prepending an indexed letter to a word code agrees with prepending to the word. -/
theorem prependWordS_spec {g D l : ℕ} (w : Word (Fin g)) (hl : l < 2 * g) :
    prependWordS g D (wordCode g D w) l = wordCode g D (letOf l hl :: w) := by
  unfold prependWordS
  conv_rhs => unfold wordCode
  refine List.flatMap_congr fun i hi => ?_
  rcases i with _ | i
  · simp [letIdx_letOf]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
    have hi' : i < D := by have := List.mem_range.1 hi; omega
    rw [show blockOf (2 * g + 1) (wordCode g D w) i = ucode (2 * g + 1) (slotVal w i) by
      unfold wordCode
      exact blockOf_flatMap (fun t => length_ucode (slotVal_le w t)) D i hi']
    simp [slotVal]

private theorem prependWordS_FP {G D L : List Bool → ℕ} {C : List Bool → List Bool}
    (hG : UnaryFn G) (hD : UnaryFn D) (hC : C ∈ FP) (hL : UnaryFn L) :
    (fun q => prependWordS (G q) (D q) (C q) (L q)) ∈ FP := by
  have hW := ((UnaryFn.const 2).mul hG.lift).add (UnaryFn.const 1)
  exact flatMap_range_mem_FP' hD (FPPred.ite_mem_FP (FPPred.eq UnaryFn.idx (UnaryFn.const 0))
    (ucode_FP hW (hL.lift.add (UnaryFn.const 1)))
    (blockOf_mem_FP hW (mem_FP_comp pairFst_mem_FP hC) (UnaryFn.idx.sub (UnaryFn.const 1))))

/-- The numbered candidates, reading the previous words from a list code. -/
def completionCandS (front : Bool) (g D : ℕ) (c : List Bool) (t : ℕ) : List Bool :=
  if front then
    if t = 0 then emptyW g D
    else prependWordS g D (wordAt g D c ((t - 1) / (2 * g))) ((t - 1) % (2 * g))
  else candS g D c t

/-- The candidate words, with left extensions expressed by reversal. -/
def completionCandW {g : ℕ} (front : Bool) (T : List (Word (Fin g))) (t : ℕ) : Word (Fin g) :=
  if front then (candW (T.map List.reverse) t).reverse else candW T t

/-- Every candidate index in range has a valid underlying enumeration slot. -/
theorem completion_validW {g : ℕ} {T : List (Word (Fin g))} {t : ℕ}
    (ht : t < nCand g T.length) : ValidW T t := by
  by_cases hz : t = 0
  · exact Or.inl hz
  · right
    have hp : 0 < 2 * g := by
      by_contra! h
      have he : g = 0 := by omega
      simp [nCand, he] at ht
      omega
    rw [Nat.div_lt_iff_lt_mul hp]
    unfold nCand at ht
    rw [mul_comm T.length]
    omega

private theorem nCand_mono {g a b : ℕ} (h : a ≤ b) : nCand g a ≤ nCand g b :=
  Nat.add_le_add_left (Nat.mul_le_mul_left (2 * g) h) 1

/-- A bounded candidate index encodes the corresponding mathematical candidate. -/
theorem completionCandS_spec {g D t : ℕ} (front : Bool) (T : List (Word (Fin g)))
    (hT : T.length ≤ D) (hl : ∀ w ∈ T, w.length < D) (ht : t < nCand g T.length) :
    completionCandS front g D (listCode g D T) t = wordCode g D (completionCandW front T t) := by
  cases front
  · exact candS_listCode hT hl (ht.trans_le (nCand_mono hT))
  · by_cases h : t = 0
    · subst t; simp [completionCandS, completionCandW, candW, emptyW_eq]
    · have hv := (completion_validW ht).resolve_left h
      have hg : 0 < 2 * g := by
        by_contra! he
        have hz : g = 0 := by omega
        simp [nCand, hz] at ht
        omega
      have hm := Nat.mod_lt (t - 1) hg
      have hlen : (t - 1) / (2 * g) < (T.map List.reverse).length := by simpa using hv
      simp only [completionCandS, completionCandW, ↓reduceIte]
      rw [ite_eq_right h, wordAt_listCode T hT (hv.trans_le hT), List.getD_eq_getElem _ _ hv,
        prependWordS_spec T[(t - 1) / (2 * g)] hm, candW, dite_eq_right (by omega),
        List.getD_eq_getElem _ _ hlen, List.getElem_map]
      simp

/-- The word candidate at a unary index is computed in polynomial time. -/
theorem completionCandS_FP {G D N : List Bool → ℕ} {C : List Bool → List Bool}
    (front : Bool) (hG : UnaryFn G) (hD : UnaryFn D) (hC : C ∈ FP) (hN : UnaryFn N) :
    (fun q => completionCandS front (G q) (D q) (C q) (N q)) ∈ FP := by
  cases front
  · exact candS_FP hG hD hC hN
  · change (fun q => if N q = 0 then emptyW (G q) (D q) else
      prependWordS (G q) (D q) (wordAt (G q) (D q) (C q) ((N q - 1) / (2 * G q)))
        ((N q - 1) % (2 * G q))) ∈ FP
    refine FPPred.ite_mem_FP (FPPred.eq hN (UnaryFn.const 0)) (emptyW_FP hG hD) ?_
    let h2 := (UnaryFn.const 2).mul hG
    let h1 := hN.sub (UnaryFn.const 1)
    exact prependWordS_FP hG hD (wordAt_FP hG hD hC (h1.div h2)) (h1.mod h2)

end Counting.OptFP
