module

public import SchubertCounting.BruhatIntervals.Demazure.Greedy
import all TauCeti.GroupTheory.Coxeter.Bruhat.Basic

/-!
# Bruhat intervals of Demazure products

The products of all subwords of a word form the lower Bruhat interval of its Demazure product.
Starting the Demazure steps at any element gives the greatest product of the two lower intervals.

## Main results

* `bruhatLE_demazureProduct_iff`: the lower interval is the set of subword products.
* `demazure_fold_isGreatest`: successive steps give the greatest product of lower intervals.

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press (1990),
  Section 5.10.
-/

@[expose] public section

namespace BruhatIntervals

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)

/-- The lower interval of a Demazure product consists of the ordinary products of its subwords. -/
theorem bruhatLE_demazureProduct_iff (word : List S) (u : W) :
    cs.BruhatLE u (demazureProduct cs word) ↔
      ∃ short : List S, short.Sublist word ∧ cs.wordProd short = u := by
  constructor
  · intro h
    have hgreedy := greedySubexpression_spec cs word
    obtain ⟨short, hshort, hproduct⟩ :=
      h.exists_sublist_wordProd_eq _ hgreedy.2.2
    exact ⟨short, hshort.trans hgreedy.1, hproduct⟩
  · rintro ⟨short, hshort, rfl⟩
    exact subword_bruhatLE_demazureProduct cs hshort

/-- Products from a lower starting element and a subword lie below the full sequence of steps. -/
theorem mul_subword_bruhatLE_fold {short word : List S} (hsub : short.Sublist word)
    {u w : W} (h : cs.BruhatLE u w) :
    cs.BruhatLE (u * cs.wordProd short) (word.foldl (demazureStep cs) w) := by
  induction hsub generalizing u w with
  | slnil => simpa only [cs.wordProd_nil, mul_one, List.foldl_nil] using h
  | cons i _ ih =>
    exact ih (h.trans (bruhatLE_demazureStep cs w i))
  | cons_cons i _ ih =>
    have hstep := (mul_simple_bruhatLE_demazureStep cs u i).trans
      (demazureStep_mono cs h i)
    simpa only [List.foldl_cons, cs.wordProd_cons, ← mul_assoc] using ih hstep

/-- Successive steps give the greatest product of the two corresponding lower intervals. -/
theorem demazure_fold_isGreatest (word : List S) (w : W) :
    let : PartialOrder W := cs.bruhatPartialOrder
    IsGreatest {z : W | ∃ a b : W, cs.BruhatLE a w ∧
      cs.BruhatLE b (demazureProduct cs word) ∧ a * b = z}
      (word.foldl (demazureStep cs) w) := by
  let : PartialOrder W := cs.bruhatPartialOrder
  refine ⟨?_, ?_⟩
  · refine ⟨w, cs.wordProd (greedySubexpression cs word w).selectedWord,
      cs.bruhatLE_refl w, ?_, greedySubexpression_product cs word w⟩
    exact subword_bruhatLE_demazureProduct cs
      (greedySubexpression cs word w).selectedWord_sublist
  · rintro z ⟨a, b, ha, hb, rfl⟩
    obtain ⟨short, hshort, rfl⟩ := (bruhatLE_demazureProduct_iff cs word b).mp hb
    exact mul_subword_bruhatLE_fold cs hshort ha

end BruhatIntervals
