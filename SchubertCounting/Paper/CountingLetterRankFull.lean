module

public import SchubertCounting.SkewFields.LetterRankSeries
public import SchubertCounting.Paper.CountingRankSecondMain

/-! # Attaining the rank in the last group

The maximum normalized rank from rounding and rank improvement is the rank of
the pencil over the free extension, since both ranks have the same maximum
coefficient defect.
-/

@[expose] public section

namespace Counting

open SkewFields Module

noncomputable section

variable {k ι : Type} [Field k] [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  {r s : ℕ}

/-- The certified normalized substitution rank equals the rank over the free extension. -/
theorem secondRankAt_eq_letterRank (C : Option ι → Matrix (Fin s) (Fin s) (SkewD k r))
    {t : ℕ} {L : Submodule (SkewD k r)ᵐᵒᵖ (Fin s → SkewD k r)} (h : SecondRankAt C t L) :
    rightRank (evalDivisionPencil FreeExtension.coeffIncl C FreeExtension.letter) = t := by
  let A := evalDivisionPencil FreeExtension.coeffIncl C FreeExtension.letter
  change rightRank A = t
  obtain ⟨_, _, ht, hmax, _⟩ := h
  have hG := letterNullity_freeExtension C
  obtain ⟨U, hU⟩ := hG.1
  change (rightNullity A : ℤ) = defect C U at hU
  have hle : (rightNullity A : ℤ) ≤ defect C L := hU.trans_le (hmax U)
  have hge : defect C L ≤ rightNullity A := hG.2 ⟨L, rfl⟩
  have hd := rightRank_add_rightNullity A
  rw [Fintype.card_fin] at hd
  omega

end

end Counting
