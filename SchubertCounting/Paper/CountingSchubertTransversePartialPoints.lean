module

public import SchubertCounting.Paper.CountingSchubertTransversePartialLift
public import SchubertCounting.FlagVarieties.Charts.Cover

/-! # Faithfulness of retained quotient points -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory FlagVarieties FlagVarieties.Foundations
open FlagVarieties.Foundations.QuotientCharts
universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ}

/-- The selected pivot coordinates present the quotient map of a flag step. -/
theorem bigCell_step_to_selectedChart {v : Equiv.Perm (Fin n)} {F : CoordinateFlag A n}
    (hF : InBigCell v F) (j : Fin (n + 1)) :
    selectedQuotientMorphism R (F.step j) =
      selectedChartPointMap R (bigCellSelection v j)
        ((bigCellParameters R hF).comp (selectedFlagChartVariables R j)) := by
  apply selectedQuotientMorphism_eq_pointMap
  exact (bigCellParameters_step hF j).symm

/-- Projected complete points on their pivot charts coincide exactly when the
retained steps coincide. The two complete flags can use different pivots. -/
theorem partial_ofRingFlag_eq_iff_of_pivot {s : ℕ} (d : Fin s → Fin (n + 1))
    (F G : CoordinateFlag A n) {v w : Equiv.Perm (Fin n)} (hF : InBigCell v F)
    (hG : InBigCell w G) :
    FlagScheme.ofRingFlag R F ≫ completeToPartialFlag R d =
      FlagScheme.ofRingFlag R G ≫ completeToPartialFlag R d ↔ ∀ i, F.step (d i) = G.step (d i) := by
  constructor
  · intro h i
    have e := congrArg (fun f => f ≫ partialFlagStep R d i) h
    simp only [Category.assoc, completeToPartialFlag_step] at e
    change simultaneousFlagRelativeMorphism R F ≫ selectedFlagChartSchemeStep R n (d i) =
      simultaneousFlagRelativeMorphism R G ≫ selectedFlagChartSchemeStep R n (d i) at e
    rw [simultaneousFlagRelativeMorphism_step, simultaneousFlagRelativeMorphism_step,
      bigCell_step_to_selectedChart hF, bigCell_step_to_selectedChart hG] at e
    exact (bigCellParameters_step hF (d i)).symm.trans
      ((selectedChartPoint_quotient_eq_of_map_eq R _ _ _ _ e).trans
        (bigCellParameters_step hG (d i)))
  · intro h
    apply partialFlagScheme_hom_ext
    · simp only [Category.assoc, completeToPartialFlag_toSpec, FlagScheme.ofRingFlag_toSpec]
    · intro i
      simp only [Category.assoc, completeToPartialFlag_step]
      change simultaneousFlagRelativeMorphism R F ≫ selectedFlagChartSchemeStep R n (d i) =
        simultaneousFlagRelativeMorphism R G ≫ selectedFlagChartSchemeStep R n (d i)
      rw [simultaneousFlagRelativeMorphism_step, simultaneousFlagRelativeMorphism_step, h i]

variable {K : Type u} [Field K] [Algebra R K]

/-- Over a field every complete flag lies in some pivot chart, so equalities of
projected points are exactly equalities of their retained steps. -/
theorem partial_ofRingFlag_eq_iff {s : ℕ} (d : Fin s → Fin (n + 1)) (F G : CoordinateFlag K n) :
    FlagScheme.ofRingFlag R F ≫ completeToPartialFlag R d =
      FlagScheme.ofRingFlag R G ≫ completeToPartialFlag R d ↔ ∀ i, F.step (d i) = G.step (d i) := by
  obtain ⟨v, hv⟩ := exists_inBigCell F
  obtain ⟨w, hw⟩ := exists_inBigCell G
  exact partial_ofRingFlag_eq_iff_of_pivot d F G hv hw

end Counting
