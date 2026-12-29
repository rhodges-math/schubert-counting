import SchubertCounting.SchubertHardness.SATPieriQuery
import SchubertCounting.Encodings.UnaryEncoding
import SchubertCounting.Permanents.BoundedCNFRead
import SchubertCounting.Permanents.CountingCookLevinPadding
import SchubertCounting.RelativizedClasses.CountAnswerResidue
import SchubertCounting.RelativizedClasses.Metric

/-! # Recovering the assignment count with one Pieri query -/

noncomputable section

namespace Sandwich

open Complexity Complexity.SAT Encodings Permanents RelativizedClasses
open scoped Classical

attribute [local irreducible] satPieriQuery

private theorem falseFormula_valid : CNFInWidth 0 [[]] ∧ CNFThree [[]] := by
  simp [CNFInWidth, CNFThree]

private def falseFormulaQuery : List Bool :=
  satPieriQuery (pair (boundedCNFCode 0 [[]]) (unaryList 1))

private theorem falseFormulaQuery_spec :
    SingleCyclePieriCode falseFormulaQuery ∧ Nat.ModEq 2 (schubert falseFormulaQuery) 0 := by
  have hzero : countCNF 0 [[]] = 0 := by
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun assignment => by simpa [CNF.eval, Clause.eval] using assignment.property⟩
  simpa only [falseFormulaQuery, unaryList, pow_one, hzero] using
    satPieriQuery_spec 0 [[]] falseFormula_valid.1 falseFormula_valid.2 1 (by decide)

/-- A false formula supplies a legal Pieri query on malformed source strings. -/
def guardedSATPieriQuery (digits : List Bool → ℕ) (wire : List Bool) : List Bool :=
  if ValidThreeCNFCode wire then satPieriQuery (pair wire (unaryList (digits wire)))
  else falseFormulaQuery

/-- A polynomial-time unary precision gives polynomial-time query construction. -/
theorem guardedSATPieriQuery_mem_FP {digits : List Bool → ℕ} (hdigits : UnaryFn digits) :
    guardedSATPieriQuery digits ∈ FP :=
  FPPred.ite_mem_FP validThreeCNFCode_fpPred
    (mem_FP_comp (mem_FP_pair id_mem_FP hdigits) satPieriQuery_mem_FP)
    (constFn_mem_FP falseFormulaQuery)

/-- The query always obeys the single-cycle restriction for positive requested precisions. -/
theorem guardedSATPieriQuery_restricted {digits : List Bool → ℕ} (hdigits : ∀ wire, 0 < digits wire)
    (wire : List Bool) : SingleCyclePieriCode (guardedSATPieriQuery digits wire) := by
  by_cases h : ValidThreeCNFCode wire
  · rw [guardedSATPieriQuery, ite_eq_left h]
    obtain ⟨N, F, rfl, hv, ht⟩ := h
    exact (satPieriQuery_spec N F hv ht _ (hdigits _)).1
  · rw [guardedSATPieriQuery, ite_eq_right h]
    exact falseFormulaQuery_spec.1

private def satCountDigits (input : List Bool) : ℕ := (pairFst input).length + 1

private theorem satCountDigits_unary : UnaryFn satCountDigits :=
  (UnaryFn.length pairFst_mem_FP).add (UnaryFn.const 1)

private def satCountFinish (wire : List Bool) : List Bool :=
  if ValidThreeCNFCode (pairFst wire) then residueCountAnswer satCountDigits wire else []

private theorem satCountFinish_mem_FP : satCountFinish ∈ FP :=
  FPPred.ite_mem_FP (validThreeCNFCode_fpPred.comp pairFst_mem_FP)
    (residueCountAnswer_mem_FP satCountDigits_unary) (constFn_mem_FP [])

private theorem satCountFinish_correct (wire : List Bool) :
    satCountFinish
      (pair wire (binaryCountCode (schubert (guardedSATPieriQuery satCountDigits wire)))) =
      binaryCountCode (threeCNFCount wire) := by
  by_cases h : ValidThreeCNFCode wire
  · rw [satCountFinish, pairFst_pair, ite_eq_left h, residueCountAnswer_pair,
      guardedSATPieriQuery, ite_eq_left h]
    obtain ⟨N, F, rfl, hv, ht⟩ := h
    rw [threeCNFCount_code N F hv ht]
    have hd : satCountDigits (boundedCNFCode N F) = N + 1 := by
      simp only [satCountDigits, boundedCNFCode, pairFst_pair, List.length_replicate]
    rw [hd]
    have hc := (satPieriQuery_spec N F hv ht (N + 1) (Nat.succ_pos N)).2
    change _ % 2 ^ (N + 1) = countCNF N F % 2 ^ (N + 1) at hc
    have hsmall := (countCNF_le N F).trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (Nat.lt_succ_self N))
    exact congrArg binaryCountCode (hc.trans (Nat.mod_eq_of_lt hsmall))
  · rw [satCountFinish, pairFst_pair, ite_eq_right h, threeCNFCount_of_invalid h]
    rfl

/-- The least residue at precision N+1 recovers all satisfying assignments with one query. -/
def satCountingMetricReduction : MetricReduction threeCNFCount schubert where
  query := guardedSATPieriQuery satCountDigits
  finish := satCountFinish
  query_mem_FP := guardedSATPieriQuery_mem_FP satCountDigits_unary
  finish_mem_FP := satCountFinish_mem_FP
  correct := satCountFinish_correct

/-- Every exact counting query is a single-cycle Pieri input. -/
theorem satCountingMetricReduction_restricted :
    satCountingMetricReduction.QueryIn SingleCyclePieriCode :=
  guardedSATPieriQuery_restricted (fun _ => Nat.succ_pos _)

end Sandwich
