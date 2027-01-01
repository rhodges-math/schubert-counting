module

public import SchubertCounting.BruhatIntervals.Demazure.Order
public import SchubertCounting.BruhatIntervals.Demazure.ParabolicGreedy
public import SchubertCounting.BruhatIntervals.Words.Parabolic
import all TauCeti.GroupTheory.Coxeter.Bruhat.Basic

/-!
# Greatest parabolic elements below a Coxeter element

The intersection of a lower Bruhat interval with a standard parabolic subgroup has a greatest
element. It is computed by retaining the letters indexed by the parabolic subset.

## Main definitions

* `parabolicProjection`: the greatest parabolic element below a given Coxeter element.

## Main results

* `parabolicProjection_spec`: the defining greatest-element property.
* `parabolicProjection_demazureProduct`: filtering any Demazure word computes the projection of
  its product.

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press (1990),
  Sections 1.10 and 5.10.
-/

@[expose] public section

namespace BruhatIntervals

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)

/-- A word on parabolic indices has its Demazure product in that parabolic subgroup. -/
theorem demazureProduct_mem_parabolic (indices : Set S) {word : List S}
    (hletters : ∀ i ∈ word, i ∈ indices) :
    demazureProduct cs word ∈ cs.parabolic indices := by
  have hgreedy := greedySubexpression_spec cs word
  rw [← hgreedy.2.2]
  exact cs.wordProd_mem_parabolic fun i hi => hletters i (hgreedy.1.subset hi)

open scoped Classical in
/-- Retaining parabolic indices computes the greatest parabolic element below a word. -/
theorem parabolic_demazure_isGreatest (indices : Set S) (word : List S) :
    let : PartialOrder W := cs.bruhatPartialOrder
    IsGreatest {u : W | u ∈ cs.parabolic indices ∧ cs.BruhatLE u (demazureProduct cs word)}
      (demazureProduct cs
        (word.filter fun i => decide (i ∈ indices))) := by
  classical
  let : PartialOrder W := cs.bruhatPartialOrder
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply demazureProduct_mem_parabolic cs indices
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  · exact demazureProduct_sublist cs List.filter_sublist
  · rintro u ⟨hu, hbelow⟩
    have hgreedy := greedySubexpression_spec cs word
    obtain ⟨short, hshort, hproduct, hlength⟩ :=
      hbelow.exists_sublist_wordProd_eq_length_eq _ hgreedy.2.2
    have hred : cs.IsReduced short := by
      rw [CoxeterSystem.IsReduced, hproduct, hlength]
    have hletters (i : S) (hi : i ∈ short) : i ∈ indices :=
      (simple_mem_parabolic_iff cs).mp
        (cs.simple_mem_parabolic_of_isReduced short hred (hproduct.symm ▸ hu) i hi)
    have hfilter : short.filter (fun i => decide (i ∈ indices)) =
        short :=
      List.filter_eq_self.mpr fun i hi => by simpa using hletters i hi
    have hsub := (hshort.trans hgreedy.1).filter
      (fun i => decide (i ∈ indices))
    rw [hfilter] at hsub
    rw [← hproduct]
    exact subword_bruhatLE_demazureProduct cs hsub

open scoped Classical in
/-- The greatest element of a standard parabolic subgroup below `w` in Bruhat order. -/
noncomputable def parabolicProjection (indices : Set S) (w : W) : W :=
  demazureProduct cs ((Classical.choose (cs.exists_isReduced w)).filter
    fun i => decide (i ∈ indices))

/-- The parabolic projection is the greatest parabolic element below its argument. -/
theorem parabolicProjection_spec (indices : Set S) (w : W) :
    let : PartialOrder W := cs.bruhatPartialOrder
    IsGreatest {u : W | u ∈ cs.parabolic indices ∧ cs.BruhatLE u w}
      (parabolicProjection cs indices w) := by
  have hred := (Classical.choose_spec (cs.exists_isReduced w)).1
  have hword := (Classical.choose_spec (cs.exists_isReduced w)).2
  have hproduct : demazureProduct cs (Classical.choose (cs.exists_isReduced w)) = w :=
    (demazureProduct_of_reduced cs hred).trans hword.symm
  simpa only [parabolicProjection, hproduct] using
    parabolic_demazure_isGreatest cs indices (Classical.choose (cs.exists_isReduced w))

open scoped Classical in
/-- Filtering any Demazure word computes the parabolic projection of its product. -/
theorem parabolicProjection_demazureProduct (indices : Set S) (word : List S) :
    parabolicProjection cs indices (demazureProduct cs word) =
      demazureProduct cs (word.filter fun i => decide (i ∈ indices)) := by
  let : PartialOrder W := cs.bruhatPartialOrder
  exact (parabolicProjection_spec cs indices (demazureProduct cs word)).unique
    (parabolic_demazure_isGreatest cs indices word)

/-- A simple-generator equivalence preserves the greatest parabolic projection. -/
theorem parabolicProjection_map {T V : Type*} [Group V] {N : CoxeterMatrix T}
    (ds : CoxeterSystem N V) (e : S ≃ T) (f : W ≃* V)
    (hs : ∀ i, f (cs.simple i) = ds.simple (e i)) (indices : Set S) (w : W) :
    f (parabolicProjection cs indices w) = parabolicProjection ds (e '' indices) (f w) := by
  classical
  obtain ⟨word, hred, hword⟩ := cs.exists_isReduced w
  have hproduct : demazureProduct cs word = w :=
    (demazureProduct_of_reduced cs hred).trans hword.symm
  have hmem (i : S) : e i ∈ e '' indices ↔ i ∈ indices := by
    constructor
    · rintro ⟨j, hj, hji⟩
      exact e.injective hji ▸ hj
    · intro hi
      exact ⟨i, hi, rfl⟩
  have hfilter : (word.filter fun i => decide (i ∈ indices)).map e =
      (word.map e).filter (fun j => decide (j ∈ e '' indices)) := by
    simp only [List.filter_map, Function.comp_def, hmem]
  calc
    f (parabolicProjection cs indices w) =
        f (parabolicProjection cs indices (demazureProduct cs word)) := by rw [hproduct]
    _ = f (demazureProduct cs (word.filter fun i => decide (i ∈ indices))) :=
      congrArg f (parabolicProjection_demazureProduct cs indices word)
    _ = demazureProduct ds ((word.filter fun i => decide (i ∈ indices)).map e) :=
      demazureProduct_map cs ds e f hs _
    _ = demazureProduct ds ((word.map e).filter fun j => decide (j ∈ e '' indices)) :=
      congrArg (demazureProduct ds) hfilter
    _ = parabolicProjection ds (e '' indices) (demazureProduct ds (word.map e)) :=
      (parabolicProjection_demazureProduct ds (e '' indices) (word.map e)).symm
    _ = parabolicProjection ds (e '' indices) (f (demazureProduct cs word)) :=
      congrArg (parabolicProjection ds (e '' indices)) (demazureProduct_map cs ds e f hs word).symm
    _ = parabolicProjection ds (e '' indices) (f w) := by rw [hproduct]

end BruhatIntervals
