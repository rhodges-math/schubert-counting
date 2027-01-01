module

public import TauCeti.GroupTheory.Coxeter.Bruhat.Basic
public import SchubertCounting.BruhatIntervals.ForMathlib.CoxeterEquivalence

/-!
# Demazure steps and products of words

The right Demazure step retains an element at a right descent and multiplies by the simple
reflection at a right ascent. Products of words are computed by successive right steps.

## Main definitions

* `demazureStep`: right multiplication that increases Coxeter length whenever possible.
* `demazureProduct`: the successive Demazure steps along a word, starting at the identity.

## Main results

* `demazureStep_mono`: every step preserves Bruhat comparisons.
* `demazureProduct_append`: concatenation is evaluated by continuing the successive steps.

## Implementation notes

Words have type `List S`. Classical decidability is local to the step and its API.

## References

* S. V. Tsaranov, *Representation and classification of Coxeter monoids*, European Journal of
  Combinatorics 11 (1990), 189–204, Theorem 1.
-/

@[expose] public section

namespace BruhatIntervals

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)

open scoped Classical in
/-- The right Demazure step at `i` multiplies by `sᵢ` exactly when Coxeter length increases. -/
noncomputable def demazureStep (w : W) (i : S) : W :=
  if cs.IsRightDescent w i then w else w * cs.simple i

/-- A right descent leaves a Demazure step unchanged. -/
theorem demazureStep_of_descent {w : W} {i : S} (h : cs.IsRightDescent w i) :
    demazureStep cs w i = w := by
  classical
  exact ite_eq_left h

/-- A right ascent makes a Demazure step ordinary right multiplication. -/
theorem demazureStep_of_ascent {w : W} {i : S} (h : ¬cs.IsRightDescent w i) :
    demazureStep cs w i = w * cs.simple i := by
  classical
  exact ite_eq_right h

/-- The simple reflection is a right descent of the result of its Demazure step. -/
theorem demazureStep_isRightDescent (w : W) (i : S) :
    cs.IsRightDescent (demazureStep cs w i) i := by
  classical
  by_cases h : cs.IsRightDescent w i
  · rwa [demazureStep_of_descent cs h]
  · rw [demazureStep_of_ascent cs h]
    apply cs.isRightDescent_iff_not_isRightDescent_mul.mpr
    simpa only [cs.simple_mul_simple_cancel_right] using h

/-- Every element lies below the result of a Demazure step in Bruhat order. -/
theorem bruhatLE_demazureStep (w : W) (i : S) :
    cs.BruhatLE w (demazureStep cs w i) := by
  classical
  by_cases h : cs.IsRightDescent w i
  · rw [demazureStep_of_descent cs h]
  · rw [demazureStep_of_ascent cs h]
    exact (cs.bruhatStep_mul_simple i
      (cs.not_isRightDescent_iff.mp h ▸ Nat.lt_succ_self _)).bruhatLE

/-- Ordinary right multiplication lies below the corresponding Demazure step. -/
theorem mul_simple_bruhatLE_demazureStep (w : W) (i : S) :
    cs.BruhatLE (w * cs.simple i) (demazureStep cs w i) := by
  classical
  by_cases h : cs.IsRightDescent w i
  · rw [demazureStep_of_descent cs h]
    exact (cs.bruhatStep_mul_simple_of_isRightDescent i h).bruhatLE
  · rw [demazureStep_of_ascent cs h]

/-- Demazure steps preserve Bruhat comparisons. -/
theorem demazureStep_mono {u w : W} (h : cs.BruhatLE u w) (i : S) :
    cs.BruhatLE (demazureStep cs u i) (demazureStep cs w i) := by
  classical
  by_cases hu : cs.IsRightDescent u i
  · rw [demazureStep_of_descent cs hu]
    exact h.trans (bruhatLE_demazureStep cs w i)
  · rw [demazureStep_of_ascent cs hu]
    by_cases hw : cs.IsRightDescent w i
    · rw [demazureStep_of_descent cs hw]
      exact h.mul_simple_of_isRightDescent i hw
    · rw [demazureStep_of_ascent cs hw]
      exact h.mul_simple_of_not_isRightDescent i hw

/-- A Demazure step increases Coxeter length by at most one. -/
theorem length_demazureStep_le (w : W) (i : S) :
    cs.length (demazureStep cs w i) ≤ cs.length w + 1 := by
  classical
  by_cases h : cs.IsRightDescent w i
  · rw [demazureStep_of_descent cs h]
    exact Nat.le_succ _
  · rw [demazureStep_of_ascent cs h, cs.not_isRightDescent_iff.mp h]

/-- The Demazure product of a word is its sequence of right steps from the identity. -/
noncomputable def demazureProduct (word : List S) : W :=
  word.foldl (demazureStep cs) 1

/-- The empty word has identity Demazure product. -/
@[simp] theorem demazureProduct_nil : demazureProduct cs [] = 1 := rfl

/-- Concatenation continues the Demazure steps from the product of the first word. -/
theorem demazureProduct_append (first second : List S) :
    demazureProduct cs (first ++ second) =
      second.foldl (demazureStep cs) (demazureProduct cs first) := by
  exact List.foldl_append

/-- Appending one letter performs one Demazure step. -/
theorem demazureProduct_append_singleton (word : List S) (i : S) :
    demazureProduct cs (word ++ [i]) = demazureStep cs (demazureProduct cs word) i := by
  rw [demazureProduct_append, List.foldl_cons, List.foldl_nil]

/-- Successive Demazure steps increase length by at most the length of the word. -/
theorem length_demazure_fold_le (word : List S) (w : W) :
    cs.length (word.foldl (demazureStep cs) w) ≤ cs.length w + word.length := by
  induction word generalizing w with
  | nil => exact Nat.le_refl _
  | cons i word ih =>
    have h := ih (demazureStep cs w i)
    have hstep := length_demazureStep_le cs w i
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- Omitting steps preserves a Bruhat comparison between their starting elements. -/
theorem demazure_fold_sublist {short word : List S} (hsub : short.Sublist word)
    {u w : W} (h : cs.BruhatLE u w) :
    cs.BruhatLE (short.foldl (demazureStep cs) u) (word.foldl (demazureStep cs) w) := by
  induction hsub generalizing u w with
  | slnil => exact h
  | cons i _ ih => exact ih (h.trans (bruhatLE_demazureStep cs w i))
  | cons_cons i _ ih => exact ih (demazureStep_mono cs h i)

/-- The Demazure product of a subword lies below that of the whole word. -/
theorem demazureProduct_sublist {short word : List S} (hsub : short.Sublist word) :
    cs.BruhatLE (demazureProduct cs short) (demazureProduct cs word) :=
  demazure_fold_sublist cs hsub (cs.bruhatLE_refl 1)

/-- The Demazure product of a reduced word equals its ordinary Coxeter product. -/
theorem demazureProduct_of_reduced {word : List S} (hred : cs.IsReduced word) :
    demazureProduct cs word = cs.wordProd word := by
  induction word using List.reverseRecOn with
  | nil => rfl
  | append_singleton word i ih =>
    have hprefix : cs.IsReduced word := by simpa using hred.take word.length
    have hascent : ¬cs.IsRightDescent (cs.wordProd word) i := by
      rw [cs.not_isRightDescent_iff, hprefix.eq]
      simpa only [cs.wordProd_append, cs.wordProd_singleton, List.length_append,
        List.length_singleton] using hred.eq
    rw [demazureProduct_append_singleton, ih hprefix, demazureStep_of_ascent cs hascent,
      cs.wordProd_append, cs.wordProd_singleton]

/-- The ordinary product of any word lies below its Demazure product. -/
theorem wordProd_bruhatLE_demazureProduct (word : List S) :
    cs.BruhatLE (cs.wordProd word) (demazureProduct cs word) := by
  induction word using List.reverseRecOn with
  | nil => exact cs.bruhatLE_refl 1
  | append_singleton word i ih =>
    rw [cs.wordProd_append, cs.wordProd_singleton, demazureProduct_append_singleton]
    exact (mul_simple_bruhatLE_demazureStep cs (cs.wordProd word) i).trans
      (demazureStep_mono cs ih i)

/-- The ordinary product of a subword lies below the Demazure product of the whole word. -/
theorem subword_bruhatLE_demazureProduct {short word : List S} (hsub : short.Sublist word) :
    cs.BruhatLE (cs.wordProd short) (demazureProduct cs word) :=
  (wordProd_bruhatLE_demazureProduct cs short).trans (demazureProduct_sublist cs hsub)

section Naturality

variable {T V : Type*} [Group V] {N : CoxeterMatrix T} (ds : CoxeterSystem N V)
  (e : S ≃ T) (f : W ≃* V) (hs : ∀ i, f (cs.simple i) = ds.simple (e i))

include hs

/-- An equivalence of simple generators preserves each right Demazure step. -/
theorem demazureStep_map (w : W) (i : S) :
    f (demazureStep cs w i) = demazureStep ds (f w) (e i) := by
  classical
  have hd : ds.IsRightDescent (f w) (e i) ↔ cs.IsRightDescent w i := by
    unfold CoxeterSystem.IsRightDescent
    rw [← hs i, ← map_mul,
      CoxeterSystem.length_eq_of_simple_equiv cs ds f e hs (w * cs.simple i),
      CoxeterSystem.length_eq_of_simple_equiv cs ds f e hs w]
  by_cases h : cs.IsRightDescent w i
  · rw [demazureStep_of_descent cs h, demazureStep_of_descent ds (hd.mpr h)]
  · rw [demazureStep_of_ascent cs h,
      demazureStep_of_ascent ds (fun h' => h (hd.mp h')), map_mul, hs]

/-- The equivalence commutes with successive steps from any starting element. -/
theorem demazure_fold_map (word : List S) (w : W) :
    f (word.foldl (demazureStep cs) w) = (word.map e).foldl (demazureStep ds) (f w) := by
  induction word generalizing w with
  | nil => rfl
  | cons i word ih =>
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, ih,
      demazureStep_map cs ds e f hs]

/-- An equivalence of simple generators preserves the Demazure product of every word. -/
theorem demazureProduct_map (word : List S) :
    f (demazureProduct cs word) = demazureProduct ds (word.map e) := by
  simpa only [demazureProduct, map_one] using demazure_fold_map cs ds e f hs word 1

end Naturality

end BruhatIntervals
