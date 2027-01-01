module

public import SchubertCounting.Paper.CountingCoeffPathBasisRun
public import SchubertCounting.Paper.CountingFPOptEchelonRank
public import SchubertCounting.Paper.CountingRankSecondSub

/-!
# Rank increases in the path basis searches

Column rank measures the right span of the columns. The same output rank is the
dimension of the left span of the rows, by reading the rows in order.
-/

@[expose] public section

namespace Counting

open Matrix Module SkewFields OptFP

variable {D : Type*} [DivisionRing D] {m n : ℕ}

private theorem pathRowPrefixRank_finrank (M : Matrix (Fin m) (Fin n) D)
    (t : ℕ) (ht : t ≤ m) :
    rowPrefixRank M t = finrank D (rowPrefixSpan M t) := by
  induction t with
  | zero =>
    have hz : {i : Fin m | i.val < 0} = ∅ := by ext i; simp
    rw [rowPrefixRank_zero, rowPrefixSpan, hz, Set.image_empty, Submodule.span_empty, finrank_bot]
  | succ t ih =>
    let i : Fin m := ⟨t, by omega⟩
    have hs := rowPrefixSpan_succ M i
    change rowPrefixSpan M (t + 1) = rowPrefixSpan M t ⊔ D ∙ M.row i at hs
    rw [hs]
    have hm := rowPrefixRank_mono M (show t ≤ t + 1 by omega)
    have hstep := rowPrefixRank_step M i
    have hjump := rowPrefixRank_jump_iff M i
    change rowPrefixRank M (t + 1) ≤ rowPrefixRank M t + 1 at hstep
    change rowPrefixRank M t < rowPrefixRank M (t + 1) ↔ M.row i ∉ rowPrefixSpan M t at hjump
    by_cases hv : M.row i ∈ rowPrefixSpan M t
    · have hle : D ∙ M.row i ≤ rowPrefixSpan M t :=
        Submodule.span_le.mpr (by simpa using hv)
      have he := sup_eq_left.mpr hle
      have hc := (not_congr hjump).mpr (not_not_intro hv)
      rw [he, ← ih (by omega)]
      omega
    · have he := Submodule.finrank_sup_span_singleton hv
      rw [he, ← ih (by omega)]
      have hc := hjump.mpr hv
      omega

/-- The right rank of a matrix is the dimension of the left span of its rows. -/
theorem coeffRightRank_eq_rowSpan (M : Matrix (Fin m) (Fin n) D) :
    rightRank M = finrank D (Submodule.span D (Set.range M.row)) := by
  rw [← rowPrefixRank_full, pathRowPrefixRank_finrank M m le_rfl, rowPrefixSpan]
  have he : {i : Fin m | i.val < m} = Set.univ := by simp
  rw [he, Set.image_univ]

variable {R X A : Type*} [DivisionRing R] [AddCommGroup X] [Module R X] [Module.Finite R X]

omit [Module.Finite R X] in
/-- A list span can be computed from the finite enumeration of the list. -/
theorem coeffPathListSpan_range (ev : List A → X) (P : List (List A)) :
    coeffPathListSpan (R := R) ev P =
        Submodule.span R (Set.range (evaluateCoeffPathList ev P)) := by
  unfold coeffPathListSpan
  congr 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨P[i], List.getElem_mem _, rfl⟩

omit [Module.Finite R X] in
private theorem coeffPathListSpan_push (ev : List A → X) (P : List (List A)) (p : List A) :
    coeffPathListSpan (R := R) ev (P ++ [p]) = coeffPathListSpan (R := R) ev P ⊔ R ∙ ev p := by
  unfold coeffPathListSpan
  have he : {w | w ∈ P ++ [p]} = {w | w ∈ P} ∪ {p} := by ext w; simp [or_comm]
  rw [he, Set.image_union, Set.image_singleton, Submodule.span_union]

/-- For an independent current list, appending a candidate increases rank exactly
when its value is outside the current span. -/
theorem coeffPathListSpan_increases (ev : List A → X) (P : List (List A)) (p : List A)
    (hP : LinearIndependent R (evaluateCoeffPathList ev P)) :
    P.length < finrank R (coeffPathListSpan (R := R) ev (P ++ [p])) ↔
      ev p ∉ coeffPathListSpan (R := R) ev P := by
  have hDim : finrank R (coeffPathListSpan (R := R) ev P) = P.length := by
    rw [coeffPathListSpan_range, finrank_span_eq_card hP, Fintype.card_fin]
  rw [coeffPathListSpan_push]
  by_cases h : ev p ∈ coeffPathListSpan (R := R) ev P
  · rw [sup_eq_left.mpr (Submodule.span_le.mpr (by simpa using h)), hDim]
    simp [h]
  · rw [Submodule.finrank_sup_span_singleton h, hDim]
    simp [h]

end Counting
