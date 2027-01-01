module

public import SchubertCounting.Paper.CountingFPNormRankDown
public import SchubertCounting.Paper.CountingRankNormAlgo

/-!
# A certified rounding routine as a mathematical rank subroutine

When the encoded rounding routine supplies a substitution with sufficiently many invertible
whole blocks, the mathematical algorithm can use that substitution. The finite-field
rounding theorem supplies witnesses outside the capacity of the code.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix FPLinearAlgebra

variable (F : FieldCode) (z : List Bool) {e n g r U : ℕ}
  [Fintype (F.K z)] (C : Fin e → Matrix (Fin n) (Fin n) (SkewD (F.K z) g))
  (ts : Fin r → F.K z) (R : ℕ → List Bool → ℕ → List Bool)

open Classical in
/-- Rank subroutines over the trial list, using the coded rounding witness when it exists. -/
noncomputable def withNormRoundCode : NormRankOps (F.K z) (Fin e) :=
  { stdNormRankOps C with
    trials := List.ofFn ts
    round := fun h Y t =>
      if hx : ∃ Y', R h (subCode F z e h Y) t = subCode F z e h Y' ∧
          HasBlocks (tensMat C Y') t then Classical.choose hx else (stdNormRankOps C).round h Y t }

/-- Distinct coded trials give a legitimate trial list, and the rounding choice meets the
mathematical specification on every tensor size. -/
theorem withNormRoundCode_spec (hTs : Function.Injective ts) :
    (withNormRoundCode F z C ts R).Spec C := by
  have hstd := stdNormRankOps_spec C
  have hnodup : (List.ofFn ts).Nodup := List.nodup_ofFn.mpr hTs
  refine {
    nodup := hnodup
    rk_eq := hstd.rk_eq
    imp_some := hstd.imp_some
    imp_none := hstd.imp_none
    round_spec := ?_ }
  intro h Y t hh hn hr
  have hcard : (List.ofFn ts).length ≤ Fintype.card (F.K z) := by
    classical
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_univ _
  have hn' : n * h < (stdNormRankOps C).trials.length := by
    change n * h < (List.ofFn ts).length at hn
    simpa only [stdNormRankOps, Finset.length_toList, Finset.card_univ] using hn.trans_le hcard
  classical
  dsimp only [withNormRoundCode]
  split_ifs with hx
  · exact (Classical.choose_spec hx).2
  · exact hstd.round_spec h Y t hh hn' hr

/-- A coded witness theorem for all admissible calls yields the rounding relation used by
the fixed-width rank loop. -/
theorem withNormRoundCode_rel
    (hR : ∀ (h : ℕ) (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z)) (t : ℕ), h ≤ U →
      0 < h → n * h < r → (t - 1) * h < rightRank (tensMat C Y) →
      ∃ Y', R h (subCode F z e h Y) t = subCode F z e h Y' ∧ HasBlocks (tensMat C Y') t) :
    NormRoundRel F z (U := U) C (withNormRoundCode F z C ts R) R := by
  intro h Y t hU hh hn hr
  have hn' : n * h < r := by
    simpa only [withNormRoundCode, List.length_ofFn] using hn
  have hx := hR h Y t hU hh hn' hr
  classical
  simpa only [withNormRoundCode, dite_eq_left hx] using (Classical.choose_spec hx).1

end FPNormRank

end Counting

