module

public import SchubertCounting.Paper.CountingUniversalTupleSkew
public import SchubertCounting.Paper.CountingLetterRankFullBase
public import SchubertCounting.Paper.CountingRankFields

/-! # Restricting the fixed affine tuple to the base field -/

@[expose] public section

namespace Counting

open Matrix Module SkewFields

variable {k K L M : Type} [Field k] [Field K] [Field L] [Field M]
variable [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
variable [Algebra k K] [Algebra k M] [IsScalarTower k K M] [FiniteDimensional k M]
variable {s l a r : ℕ}

namespace FoldedSquareData

variable (T : FoldedSquareData (K := K) (L := L) (M := M) s (l + 1))

/-- The base-field size after replacing scalars by their regular representation. -/
noncomputable abbrev regularSize : ℕ := (T.m + 1) * finrank k M

/-- The fixed affine specialization over the original field. -/
noncomputable def regular :
    Fin l → Matrix (Fin (T.regularSize (k := k))) (Fin (T.regularSize (k := k))) k :=
  fun i => regularSubMatrix (Module.finBasis k M) (T.affine i)

/-- Restriction of scalars preserves fullness of the fixed tuple. -/
theorem regular_full_of_no_shrink (hs : 1 ≤ s) (ha : a ≤ s)
    (C : Option (Fin l) → Matrix (Fin a) (Fin a) (SkewD k r))
    (hU : ∀ U : Submodule (SkewD K r)ᵐᵒᵖ (Fin a → SkewD K r),
      finrank (SkewD K r)ᵐᵒᵖ U ≤ finrank (SkewD K r)ᵐᵒᵖ (imgSum (extC K C) U)) :
    IsUnit (tensMat C (optLetter (T.regular (k := k)))) := by
  have hM := T.affine_full_skew hs ha (extC K C) hU
  rw [secondMat_eq_tensMat, extC_extC] at hM
  rw [← secondMat_eq_tensMat] at hM
  exact letterAffine_regular (Module.finBasis k M) C T.affine hM

/-- Singularity at the fixed base-field tuple certifies a shrinking right space
over the working field. -/
theorem regular_singular_shrink (hs : 1 ≤ s) (ha : a ≤ s)
    (C : Option (Fin l) → Matrix (Fin a) (Fin a) (SkewD k r))
    (hSing : ¬ IsUnit (tensMat C (optLetter (T.regular (k := k))))) :
    ∃ U : Submodule (SkewD K r)ᵐᵒᵖ (Fin a → SkewD K r),
      finrank (SkewD K r)ᵐᵒᵖ (imgSum (extC K C) U) < finrank (SkewD K r)ᵐᵒᵖ U := by
  by_contra! h
  exact hSing (T.regular_full_of_no_shrink hs ha C h)

end FoldedSquareData

end Counting
