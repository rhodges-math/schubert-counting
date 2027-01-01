module

public import SchubertCounting.Paper.CountingSpanAlgebraicResidue
public import SchubertCounting.Paper.CountingSpanGenericResidue

/-! # The complex residue field of the geometric generic target -/

@[expose] public section

namespace Counting

/-- The algebraic closure of the real-valued target field has residue field `ℂ`. -/
theorem geometricGeneric_complexResidue {n : ℕ} (ω : LowerPos n → ℝ)
    (hω : LinearIndependent ℚ ω) : ComplexResidue (geometricGenericValuation ω) := by
  have hb : ComplexResidue (genericTargetValuation ω) := by
    obtain ⟨hConst, hExists⟩ := genericTarget_complexResidue ω hω
    have hMap : algebraMap ℂ (GenericTargetField n) = genericTargetConstantMap n := by
      unfold genericTargetConstantMap
      rw [IsScalarTower.algebraMap_eq ℂ (MvPolynomial (LowerPos n) ℂ),
        MvPolynomial.algebraMap_eq]
    constructor
    · intro c hc
      rw [hMap]
      exact hConst c hc
    · intro x hx
      obtain ⟨c, hc⟩ := hExists x hx
      exact ⟨c, by rw [hMap]; exact hc⟩
  exact hb.of_algebraic_extension (geometricGenericValuation_base ω)

end Counting
