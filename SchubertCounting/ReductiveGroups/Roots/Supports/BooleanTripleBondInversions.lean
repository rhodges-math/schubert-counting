module

public import SchubertCounting.ReductiveGroups.Roots.Supports.TripleBondPositiveRoots

/-!
# Boolean Triple Bond Inversions

The two Boolean inversions that can live on an occupied triple bond. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups
attribute [local instance] Classical.decEq

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced]

omit [IsDomain R] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem root_eq_of_simpleRootCoeffInt_eq (b : P.Base) (x y : ι)
    (h : ∀ k : b.support,
      simpleRootCoeffInt b x k = simpleRootCoeffInt b y k) : x = y := by
  apply P.root.injective
  have heq : P.rootSpanMem ℤ x = P.rootSpanMem ℤ y := by
    apply b.toWeightBasisInt.repr.injective
    apply Finsupp.ext
    intro k
    exact h k
  exact congrArg Subtype.val heq

end ReductiveGroups
