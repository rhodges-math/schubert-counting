module

public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupBorelTangent
public import SchubertCounting.ReductiveGroups.Roots.Coxeter.LongestCount

/-!
# Counting Borel root characters

The characters indexing Borel root coordinates correspond exactly to the positive
roots selected by the Borel subgroup. Their number is therefore the inversion
count of the longest Weyl element.
-/

@[expose] public section

noncomputable section

namespace ReductiveGroups.ReductiveGroupData

open TauCeti

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] (G : ReductiveGroupData K)

/-- The positive root corresponding to a character indexing a Borel root coordinate. -/
def borelCharacterToRoot (i : borelRootCharacterIndex G.borelIdeal G.torusSplit) :
    {r : G.rootIndex // G.rootBase.IsPos r} :=
  ⟨G.characterRootEquiv (borelRootCharacterOccurring G.borelIdeal G.torusSplit i),
    borelRootBase_isPos G.torusIdeal G.borelIdeal G.borel_le_torus G.isMaximalTorus
      G.isBorel G.torusSplit G.split_surjective G.split_eq_zero G.reductive i⟩

/-- The characters indexing Borel root coordinates correspond exactly to positive roots. -/
def borelCharacterRootEquiv :
    borelRootCharacterIndex G.borelIdeal G.torusSplit ≃
      {r : G.rootIndex // G.rootBase.IsPos r} :=
  Equiv.ofBijective G.borelCharacterToRoot ⟨by
    intro i j h
    apply Subtype.ext
    have hroot := congrArg Subtype.val h
    have hchar := G.characterRootEquiv.injective hroot
    exact congrArg
      (fun a : {χ : G.characters //
          affineGroupCharacterWeightSpace G.torusSplit χ ≠ ⊥ ∧ χ ≠ 1} => a.val) hchar, by
    intro r
    have hle : G.rootWeightSpace r.val ≤ G.borelTangent.toSubmodule :=
      (G.rootWeightSpace_le_borel r.val).mpr r.property
    have hne : G.borelTangent.toSubmodule ⊓
        affineGroupCharacterWeightSpace G.torusSplit (G.rootCharacter r.val) ≠ ⊥ := by
      change G.borelTangent.toSubmodule ⊓ G.rootWeightSpace r.val ≠ ⊥
      rw [inf_eq_right.mpr hle]
      exact G.rootWeightSpace_ne_bot r.val
    let i : borelRootCharacterIndex G.borelIdeal G.torusSplit :=
      ⟨G.rootCharacter r.val, G.rootCharacter_ne_one r.val, hne⟩
    refine ⟨i, Subtype.ext ?_⟩
    change G.characterRootEquiv (borelRootCharacterOccurring G.borelIdeal G.torusSplit i) = r.val
    have he : borelRootCharacterOccurring G.borelIdeal G.torusSplit i =
        G.characterRootEquiv.symm r.val := by
      apply Subtype.ext
      rfl
    rw [he, Equiv.apply_symm_apply]⟩

end ReductiveGroupData
