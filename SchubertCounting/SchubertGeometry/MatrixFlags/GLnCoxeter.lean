module

public import SchubertCounting.BruhatIntervals.Permutations.Size
public import SchubertCounting.BruhatIntervals.ForMathlib.CoxeterEquivalence
public import SchubertCounting.BruhatIntervals.Demazure.Product
public import SchubertCounting.BruhatIntervals.Demazure.Parabolic
public import SchubertCounting.ReductiveGroups.Roots.TypeA.GLnSimpleRoots
public import SchubertCounting.ReductiveGroups.Roots.TypeA.GLnWeyl
public import SchubertCounting.ReductiveGroups.Roots.Coxeter.PresentationWordPropertyCoxeter

/-!
# The permutation and general-linear Coxeter systems

The proved Weyl equivalence carries the adjacent coordinate transpositions to the
already constructed simple reflections. Both existing Coxeter systems therefore have
the same word evaluations, lengths, reduced expressions and Bruhat comparisons.
-/

@[expose] public section

namespace BruhatIntervals.TypeA

noncomputable section

open ReductiveGroups.GLn

universe u
variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

/-- The Weyl equivalence preserves each simple generator. -/
theorem permutationWeyl_simple (n : ℕ) (i : Fin (n - 1)) :
    permutationWeylEquiv K n ((permutationCoxeterSystem n).simple i) =
      (ReductiveGroups.weylCoxeterSystem (groupData K n).rootBase).simple
        (simpleRootEquiv K n i) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [permutationCoxeterSystem_simple, ReductiveGroups.weylCoxeterSystem_simple]
    apply ReductiveGroups.weylGroupToPerm_injective (groupData K (n + 1)).rootBase
    exact (permutationWeylEquiv_action K (n + 1) (Equiv.swap i.castSucc i.succ)).trans
      ((coordinateRootAction_swap K (n + 1) i.castSucc i.succ
        (ne_of_lt i.castSucc_lt_succ)).trans (by
          rw [ReductiveGroups.weylGroupToPerm_simple, simpleRootEquiv_succ]))

end

end BruhatIntervals.TypeA
