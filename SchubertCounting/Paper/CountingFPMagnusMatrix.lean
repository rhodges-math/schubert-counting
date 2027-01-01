module

public import SchubertCounting.Paper.CountingFPCanonWord
public import SchubertCounting.SkewFields.MagnusBounds

/-!
# Integer matrix operations for the Magnus comparison

A transition entry is determined by one letter slot. Fixed-width integer products and bounded
sums compute the action on a column, its transpose on a row, and the test of a row on a column.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix

/-- The contribution of a letter slot to a transition, or to the loop of an inverse letter. -/
def slotMag (s j : ℕ) (loop : Bool) : ℤ :=
  if 0 < s ∧ (s - 1) / 2 = j then
    if s % 2 = 0 then -1 else if loop then 0 else 1
  else 0

private theorem slotMag_letIdx {g : ℕ} (ℓ : Fin g × Bool) (j : Fin g) (loop : Bool) :
    slotMag (letIdx ℓ + 1) j loop =
      if ℓ.1 = j then if ℓ.2 then (if loop then 0 else 1) else -1 else 0 := by
  obtain ⟨i, _ | _⟩ := ℓ
  · have hd : (2 * (i : ℕ) + 1) / 2 = i := by omega
    have hm : (2 * (i : ℕ) + 1 + 1) % 2 = 0 := by omega
    have hn : 0 < 2 * (i : ℕ) + 1 + 1 := by omega
    simp [slotMag, letIdx, hd, hm, hn, Fin.ext_iff]
  · have hd : 2 * (i : ℕ) / 2 = i := by omega
    simp [slotMag, letIdx, hd, Fin.ext_iff]

/-- The entry of the Magnus matrix, read from a code. -/
def magEnt (g : ℕ) (c : List Bool) (j i k : ℕ) : ℤ :=
  if i < k then slotMag (slotS g c (k - 1)) j false
  else if i = k ∧ 0 < i then slotMag (slotS g c (i - 1)) j true else 0

/-- The code of a word gives the coefficients of its Magnus matrices. -/
theorem magEnt_wordCode {g D : ℕ} (x : List (Fin g × Bool)) (hx : x.length ≤ D)
    (j : Fin g) (i k : Fin (x.length + 1)) :
    magEnt g (wordCode g D x) j i k = magnusMat x j i k := by
  unfold magEnt magnusMat magnusEntry
  simp only [Matrix.of_apply]
  by_cases h : (i : ℕ) < k
  · have hk : (k : ℕ) - 1 < x.length := by have := k.isLt; omega
    rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by omega), add_zero,
      slotS_wordCode x (hk.trans_le hx), slotVal, stepCoeff, List.getElem?_eq_getElem hk]
    exact slotMag_letIdx _ _ _
  · rw [ite_eq_right h, ite_eq_right h, zero_add]
    by_cases hi : (i : ℕ) = k ∧ 0 < (i : ℕ)
    · have hk : (i : ℕ) - 1 < x.length := by have := i.isLt; omega
      rw [ite_eq_left hi, ite_eq_left ⟨hi.1.symm, hi.2⟩,
        slotS_wordCode x (hk.trans_le hx), slotVal, loopCoeff, List.getElem?_eq_getElem hk]
      obtain ⟨a, _ | _⟩ := x[(i : ℕ) - 1] <;> simp [slotMag_letIdx]
    · rw [ite_eq_right hi, ite_eq_right (fun h' => hi ⟨h'.1.symm, h'.2⟩)]

/-- The dot product of two integer vectors on their fixed-width codes. -/
def intDotS (W n : ℕ) (u v : List Bool) : List Bool :=
  sumWords W (fun i => wmul (blockOf W u i) (blockOf W v i)) n

/-- The dot product on codes gives the encoded integer dot product. -/
theorem intDotS_vecStr {W n : ℕ} (u v : Fin n → ℤ) :
    intDotS W n (vecStr W (padVec u) n) (vecStr W (padVec v) n) = word W (u ⬝ᵥ v) := by
  have he : (∑ i : Fin n, u i * v i) = ∑ i ∈ Finset.range n, padVec u i * padVec v i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [padVec, i.isLt]
  rw [intDotS, dotProduct, he]
  exact sumWords_eq fun i hi => by rw [blockOf_vecStr hi, blockOf_vecStr hi, wmul_word]

/-- The action of a Magnus matrix, or its transpose, on a fixed-width vector code. -/
def magActS (W g : ℕ) (x : List Bool) (n j : ℕ) (tr : Bool) (v : List Bool) : List Bool :=
  (List.range n).flatMap fun i => sumWords W (fun k =>
    wmul (word W (if tr then magEnt g x j k i else magEnt g x j i k)) (blockOf W v k)) n

/-- The action computes multiplication by the Magnus matrix or its transpose. -/
theorem magActS_vecStr {W g D : ℕ} (x : List (Fin g × Bool)) (hx : x.length ≤ D)
    (j : Fin g) (tr : Bool) (v : Fin (x.length + 1) → ℤ) :
    magActS W g (wordCode g D x) (x.length + 1) j tr (vecStr W (padVec v) (x.length + 1)) =
      vecStr W (padVec ((if tr then (magnusMat x j)ᵀ else magnusMat x j) *ᵥ v)) (x.length + 1) := by
  let E := if tr then (magnusMat x j)ᵀ else magnusMat x j
  refine flatMap_range_eq_vecStr fun i hi => ?_
  rw [show padVec (E *ᵥ v) i = (E *ᵥ v) ⟨i, hi⟩ from dite_eq_left hi]
  have he : (∑ k, E ⟨i, hi⟩ k * v k) = ∑ k ∈ Finset.range (x.length + 1),
      padMat E i k * padVec v k := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by simp [padMat, padVec, hi, k.isLt]
  rw [mulVec, dotProduct, he]
  refine sumWords_eq fun k hk => ?_
  rw [blockOf_vecStr hk, wmul_word]
  have e : (if tr then magEnt g (wordCode g D x) j k i
      else magEnt g (wordCode g D x) j i k) = E ⟨i, hi⟩ ⟨k, hk⟩ := by
    cases tr
    · exact magEnt_wordCode x hx j ⟨i, hi⟩ ⟨k, hk⟩
    · exact magEnt_wordCode x hx j ⟨k, hk⟩ ⟨i, hi⟩
  rw [e, padMat, dite_eq_left ⟨hi, hk⟩]

/-- The matrix action produces a vector of the specified code width. -/
theorem length_magActS (W g : ℕ) (x : List Bool) (n j : ℕ) (tr : Bool) (v : List Bool) :
    (magActS W g x n j tr v).length = n * W := by
  refine length_flatMap_range_const _ _ _ fun _ => ?_
  exact length_sumWords (fun _ => by rw [length_wmul, length_word]) n

section Polytime

variable {W G N I J K : List Bool → ℕ} {X U V : List Bool → List Bool}

private theorem slotMag_wordFn (hW : UnaryFn W) (hI : UnaryFn I) (hJ : UnaryFn J) (loop : Bool) :
    WordFn W fun q => slotMag (I q) (J q) loop :=
  WordFn.ite ((FPPred.lt (UnaryFn.const 0) hI).and
    (FPPred.eq ((hI.sub (UnaryFn.const 1)).div (UnaryFn.const 2)) hJ))
    (WordFn.ite (FPPred.eq (hI.mod (UnaryFn.const 2)) (UnaryFn.const 0))
      (WordFn.const hW (-1)) (WordFn.const hW (if loop then 0 else 1)))
    (WordFn.zero hW)

/-- Each Magnus matrix entry has a polynomial-time integer word. -/
theorem magEnt_wordFn (hW : UnaryFn W) (hG : UnaryFn G) (hX : X ∈ FP)
    (hJ : UnaryFn J) (hI : UnaryFn I) (hK : UnaryFn K) :
    WordFn W fun q => magEnt (G q) (X q) (J q) (I q) (K q) :=
  WordFn.ite (FPPred.lt hI hK)
    (slotMag_wordFn hW (slotS_unary hG hX (hK.sub (UnaryFn.const 1))) hJ false)
    (WordFn.ite ((FPPred.eq hI hK).and (FPPred.lt (UnaryFn.const 0) hI))
      (slotMag_wordFn hW (slotS_unary hG hX (hI.sub (UnaryFn.const 1))) hJ true)
      (WordFn.zero hW))

/-- The integer dot product on fixed-width codes is polynomial-time. -/
theorem intDotS_FP (hW : UnaryFn W) (hN : UnaryFn N) (hU : U ∈ FP) (hV : V ∈ FP) :
    (fun q => intDotS (W q) (N q) (U q) (V q)) ∈ FP := by
  have hW' := hW.comp pairFst_mem_FP
  exact sumWords_mem_FP hW hN
    (wmul_mem_FP (blockOf_mem_FP hW' (mem_FP_comp pairFst_mem_FP hU) UnaryFn.idx)
      (blockOf_mem_FP hW' (mem_FP_comp pairFst_mem_FP hV) UnaryFn.idx))
    fun _ _ => by rw [length_wmul, length_blockOf]

/-- The Magnus matrix action on codes is polynomial-time. -/
theorem magActS_FP (hW : UnaryFn W) (hG : UnaryFn G) (hN : UnaryFn N) (hX : X ∈ FP)
    (hJ : UnaryFn J) (tr : Bool) (hV : V ∈ FP) :
    (fun q => magActS (W q) (G q) (X q) (N q) (J q) tr (V q)) ∈ FP := by
  have hW' := hW.comp pairFst_mem_FP
  have hW₂ := hW.comp ctx₂_mem_FP
  have hG₂ := hG.comp ctx₂_mem_FP
  have hX₂ := mem_FP_comp ctx₂_mem_FP hX
  have hJ₂ := hJ.comp ctx₂_mem_FP
  have hm : WordFn (fun y => W (pairFst (pairFst y))) fun q =>
      if tr then magEnt (G (pairFst (pairFst q))) (X (pairFst (pairFst q)))
        (J (pairFst (pairFst q))) (pairSnd q).length (pairSnd (pairFst q)).length
      else magEnt (G (pairFst (pairFst q))) (X (pairFst (pairFst q)))
        (J (pairFst (pairFst q))) (pairSnd (pairFst q)).length (pairSnd q).length := by
    cases tr
    · exact magEnt_wordFn hW₂ hG₂ hX₂ hJ₂ UnaryFn.idxOuter UnaryFn.idx
    · exact magEnt_wordFn hW₂ hG₂ hX₂ hJ₂ UnaryFn.idx UnaryFn.idxOuter
  exact flatMap_range_mem_FP' hN
    (sumWords_mem_FP hW' (hN.comp pairFst_mem_FP) (wmul_mem_FP hm
      (blockOf_mem_FP hW₂ (mem_FP_comp ctx₂_mem_FP hV) UnaryFn.idx))
      fun _ _ => by rw [length_wmul, length_word])

end Polytime

end CanonFP
end Counting
