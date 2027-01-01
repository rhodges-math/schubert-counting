module

public import SchubertCounting.Paper.CountingRankLabelProfileOrder

/-! # The row of a concrete label at each final registered output -/

@[expose] public section

namespace Counting.RankExample

open Finset

attribute [local irreducible] exampleU exampleV exampleZ exampleLabel numParams
attribute [local irreducible] pathProfiles exampleOutputs exampleOutputProfile exampleAnchorIndex
attribute [local irreducible] examplePosition

private theorem nonAnchorAt_of_order {n d m b : ℕ}
    (L : Label n d) (I : Finset (Fin m)) (pos : Fin m ≃o LowerPos n)
    (hI : I.card = b) (hDim : d = b) (hL : Fintype.card L.NonAnchor = d)
    (hPos : ∀ i, i ∈ I ↔ L.anchor (pos i) ≠ pos i) (k : Fin d) :
    L.nonAnchorAt hL k = pos (I.orderEmbOfFin hI (k.cast hDim)) := by
  let E : ↥I ≃o L.NonAnchor :=
    { toEquiv := pos.toEquiv.subtypeEquiv hPos
      map_rel_iff' := by
        intro i j
        change pos i.val ≤ pos j.val ↔ i.val ≤ j.val
        exact pos.le_iff_le }
  let enum : Fin d ≃o L.NonAnchor :=
    (Fin.castOrderIso hDim).trans ((I.orderIsoOfFin hI).trans E)
  have hEnum : enum = Fintype.orderIsoFinOfCardEq L.NonAnchor hL := Subsingleton.elim _ _
  change ((Fintype.orderIsoFinOfCardEq L.NonAnchor hL) k).val = (enum k).val
  exact congrArg (fun o : Fin d ≃o L.NonAnchor => (o k).val) hEnum.symm

/-- Chart nonanchor indices agree with the increasing numerical enumeration. -/
theorem exampleLabel_nonAnchorAt_position (second : Bool) (k : Fin exampleParamCount) :
    (exampleLabel second).nonAnchorAt (exampleLabel_isLabel second).card_nonAnchor k =
      examplePosition ((exampleNonanchors second).orderEmbOfFin
        (exampleNonanchors_card second) (k.cast example_numParams)) := by
  refine nonAnchorAt_of_order (exampleLabel second) (exampleNonanchors second) examplePosition
    (exampleNonanchors_card second) example_numParams (exampleLabel_isLabel second).card_nonAnchor
    ?_ k
  intro i
  rw [exampleLabel_anchor_at]
  simp only [exampleNonanchors, mem_filter, mem_univ, true_and]
  exact (not_congr examplePosition.injective.eq_iff).symm

private theorem exampleExponentMatrix_profile (second : Bool) (i j : Fin 60) :
    exampleExponentMatrix second i j =
      (exampleOutputProfile second
        ((exampleNonanchors second).orderEmbOfFin
          (exampleNonanchors_card second) i)).exponent j := by
  change (((nonrootProfiles ((pathProfiles second).getD #[])).toArray[i.val]?).map
    (·.exponent j.val)).getD 0 = _
  rw [nonrootProfiles_ordered, List.getElem?_toArray, List.getElem?_ofFn, dite_eq_left i.isLt]
  rfl

/-- The concrete label row at a nonanchor is the exponent row of the propagated
profile at its final update variable. -/
theorem exampleLabel_profileRow (second : Bool) (i : Fin 105) (j : Fin exampleParamCount)
    (hi : exampleAnchorIndex second i ≠ i) :
    (exampleLabel second).row (examplePosition i) j =
      (exampleOutputProfile second i).exponent (j.cast example_numParams).val := by
  let L := exampleLabel second
  let hL := exampleLabel_isLabel second
  have he : L.anchor (examplePosition i) ≠ examplePosition i := by
    change (exampleLabel second).anchor (examplePosition i) ≠ examplePosition i
    rw [exampleLabel_anchor_at]
    exact fun h => hi (examplePosition.injective h)
  obtain ⟨k, hk⟩ := L.exists_nonAnchorAt hL.card_nonAnchor he
  have hSame := examplePosition.injective
    ((exampleLabel_nonAnchorAt_position second k).symm.trans hk)
  rw [← hk, exampleLabel_nonanchorRow, exampleExponentMatrix_profile, hSame]

end Counting.RankExample
