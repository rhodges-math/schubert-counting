module

public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupRootData
public import SchubertCounting.ReductiveGroups.Groups.Representatives.CharacterReflection

/-! # Fixed rank-one parameters in the original reductive group -/

@[expose] public section

noncomputable section
namespace ReductiveGroups.ReductiveGroupData
open TauCeti
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] (G : ReductiveGroupData K)

/-- The root reflection point selected by the corresponding rank-one subgroup. -/
def reflectionPoint (r : G.rootIndex) : G.points :=
  characterReflectionPoint G.torusIdeal G.isMaximalTorus G.torusSplit G.split_surjective
    G.split_eq_zero G.reductive (G.characterRootEquiv.symm r)

/-- The positive additive root map chosen in the simple-root rank-one pair. -/
def simpleRootMap (i : G.rootBase.support) :
    G.coordinateAlgebra →ₐc[K] SymmetricAlgebra K K :=
  (characterSl2PairChoice G.torusIdeal G.isMaximalTorus G.torusSplit G.split_surjective
    G.split_eq_zero G.reductive (G.characterRootEquiv.symm i.val)).1

/-- The negative additive root map chosen in the simple-root rank-one pair. -/
def negativeSimpleRootMap (i : G.rootBase.support) :
    G.coordinateAlgebra →ₐc[K] SymmetricAlgebra K K :=
  (characterSl2PairChoice G.torusIdeal G.isMaximalTorus G.torusSplit G.split_surjective
    G.split_eq_zero G.reductive (G.characterRootEquiv.symm i.val)).2

end ReductiveGroups.ReductiveGroupData
