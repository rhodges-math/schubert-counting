module

public import SchubertCounting.BruhatIntervals.Demazure.Order

/-!
# The binary Demazure product

The binary product is evaluated by the right steps of a reduced expression of its second factor.
Its characterization as the greatest product of two lower Bruhat intervals makes this independent
of the chosen expression and gives associativity.

## Main definitions

* `demazureMul`: the binary Demazure product on a Coxeter group.

## Main results

* `demazureMul_spec`: the product is the greatest product of the two lower intervals.

## References

* S. V. Tsaranov, *Representation and classification of Coxeter monoids*, European Journal of
  Combinatorics 11 (1990), 189–204, Theorem 1.
-/

@[expose] public section

namespace BruhatIntervals

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)

/-- The binary Demazure product, evaluated along a reduced expression of the second factor. -/
noncomputable def demazureMul (u v : W) : W :=
  (Classical.choose (cs.exists_isReduced v)).foldl (demazureStep cs) u

/-- The Demazure product is the greatest product of the two lower Bruhat intervals. -/
theorem demazureMul_spec (u v : W) :
    let : PartialOrder W := cs.bruhatPartialOrder
    IsGreatest {z : W | ∃ a b : W, cs.BruhatLE a u ∧ cs.BruhatLE b v ∧ a * b = z}
      (demazureMul cs u v) := by
  have hred := (Classical.choose_spec (cs.exists_isReduced v)).1
  have hword := (Classical.choose_spec (cs.exists_isReduced v)).2
  have hproduct : demazureProduct cs (Classical.choose (cs.exists_isReduced v)) = v :=
    (demazureProduct_of_reduced cs hred).trans hword.symm
  simpa only [demazureMul, hproduct] using
    demazure_fold_isGreatest cs (Classical.choose (cs.exists_isReduced v)) u

/-- Any word may be used to evaluate multiplication by its Demazure product. -/
theorem demazureMul_eq_fold (u : W) (word : List S) :
    demazureMul cs u (demazureProduct cs word) = word.foldl (demazureStep cs) u := by
  let : PartialOrder W := cs.bruhatPartialOrder
  exact (demazureMul_spec cs u (demazureProduct cs word)).unique
    (demazure_fold_isGreatest cs word u)

/-- Binary multiplication of two word products is the product of their concatenation. -/
theorem demazureMul_demazureProducts (first second : List S) :
    demazureMul cs (demazureProduct cs first) (demazureProduct cs second) =
      demazureProduct cs (first ++ second) := by
  rw [demazureMul_eq_fold, demazureProduct_append]

/-- A simple-generator equivalence preserves binary Demazure multiplication. -/
theorem demazureMul_map {T V : Type*} [Group V] {N : CoxeterMatrix T}
    (ds : CoxeterSystem N V) (e : S ≃ T) (f : W ≃* V)
    (hs : ∀ i, f (cs.simple i) = ds.simple (e i)) (u v : W) :
    f (demazureMul cs u v) = demazureMul ds (f u) (f v) := by
  obtain ⟨word, hred, hword⟩ := cs.exists_isReduced v
  have hproduct : demazureProduct cs word = v :=
    (demazureProduct_of_reduced cs hred).trans hword.symm
  calc
    f (demazureMul cs u v) = f (demazureMul cs u (demazureProduct cs word)) := by rw [hproduct]
    _ = f (word.foldl (demazureStep cs) u) := congrArg f (demazureMul_eq_fold cs u word)
    _ = (word.map e).foldl (demazureStep ds) (f u) := demazure_fold_map cs ds e f hs word u
    _ = demazureMul ds (f u) (demazureProduct ds (word.map e)) :=
      (demazureMul_eq_fold ds (f u) (word.map e)).symm
    _ = demazureMul ds (f u) (f (demazureProduct cs word)) :=
      congrArg (demazureMul ds (f u)) (demazureProduct_map cs ds e f hs word).symm
    _ = demazureMul ds (f u) (f v) := by rw [hproduct]

/-- The identity is a right identity for Demazure multiplication. -/
@[simp] theorem demazureMul_one (u : W) : demazureMul cs u 1 = u := by
  simpa only [demazureProduct_nil, List.foldl_nil] using demazureMul_eq_fold cs u []

/-- The identity is a left identity for Demazure multiplication. -/
@[simp] theorem one_demazureMul (v : W) : demazureMul cs 1 v = v := by
  obtain ⟨word, hred, hword⟩ := cs.exists_isReduced v
  rw [hword, ← demazureProduct_of_reduced cs hred, demazureMul_eq_fold]
  rfl

end BruhatIntervals
