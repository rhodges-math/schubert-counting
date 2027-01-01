module

public import SchubertCounting.Paper.CountingFPOptEchelonFP
public import SchubertCounting.Paper.CountingRankSecondSub

/-!
# Selecting a basis from a rectangular column span

Reading the columns in order and testing prefix ranks selects the first independent
columns. Their span equals that of the full matrix. The selected column count is
the original rank, so the resulting matrix has full column rank.
-/

@[expose] public section

namespace Counting.OptFP

open Matrix Module SkewFields LinearProgramming

variable {D : Type*} [DivisionRing D] {m n : ℕ}

/-- The right span of the first `t` columns. -/
def colPrefixSpan (B : Matrix (Fin m) (Fin n) D) (t : ℕ) : Submodule Dᵐᵒᵖ (Fin m → D) :=
  Submodule.span Dᵐᵒᵖ (B.col '' {j | j.val < t})

/-- The rank of the first `t` columns. -/
noncomputable def colPrefixRank (B : Matrix (Fin m) (Fin n) D) (t : ℕ) : ℕ :=
  finrank Dᵐᵒᵖ (colPrefixSpan B t)

private theorem colPrefixSpan_succ (B : Matrix (Fin m) (Fin n) D) (i : Fin n) :
    colPrefixSpan B (i.val + 1) = colPrefixSpan B i.val ⊔ Dᵐᵒᵖ ∙ B.col i := by
  have he : {j : Fin n | j.val < i.val + 1} = insert i {j | j.val < i.val} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
    omega
  simp only [colPrefixSpan, he, Set.image_insert_eq, Submodule.span_insert, sup_comm]

/-- After the final column, the prefix span equals the matrix range. -/
theorem colPrefixSpan_full (B : Matrix (Fin m) (Fin n) D) :
    colPrefixSpan B n = LinearMap.range (mulVecRight B) := by
  rw [range_mulVecRight_eq_span, colPrefixSpan]
  have h : {j : Fin n | j.val < n} = Set.univ := Set.eq_univ_of_forall fun j => j.isLt
  rw [h, Set.image_univ]
  rfl

private theorem colPrefixRank_mono (B : Matrix (Fin m) (Fin n) D) :
    Monotone (colPrefixRank B) := fun _ _ h =>
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono fun _ hi => hi.trans_le h))

private theorem colPrefixRank_step (B : Matrix (Fin m) (Fin n) D) (i : Fin n) :
    colPrefixRank B (i.val + 1) ≤ colPrefixRank B i.val + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (colPrefixSpan B i.val) (Dᵐᵒᵖ ∙ B.col i)
  have hd : finrank Dᵐᵒᵖ (Dᵐᵒᵖ ∙ B.col i) ≤ 1 :=
    (finrank_span_le_card {B.col i}).trans (by simp)
  rw [← colPrefixSpan_succ] at h
  unfold colPrefixRank
  omega

/-- If `j` is below the rank of the first `t` columns, some column `i < t` raises the prefix rank
from exactly `j`. -/
theorem colPivot_search (B : Matrix (Fin m) (Fin n) D) {t j : ℕ}
    (ht : t ≤ n) (hj : j < colPrefixRank B t) :
    ∃ i < t, colPrefixRank B i = j ∧ j < colPrefixRank B (i + 1) := by
  induction t with
  | zero =>
    have he : {i : Fin n | i.val < 0} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun i h => Nat.not_lt_zero i.val h
    rw [colPrefixRank, colPrefixSpan, he, Set.image_empty, Submodule.span_empty, finrank_bot] at hj
    omega
  | succ t ih =>
    by_cases h : j < colPrefixRank B t
    · obtain ⟨i, hi, hp⟩ := ih (by omega) h
      exact ⟨i, by omega, hp⟩
    · have hstep := colPrefixRank_step B ⟨t, by omega⟩
      change colPrefixRank B (t + 1) ≤ colPrefixRank B t + 1 at hstep
      exact ⟨t, by omega, by omega, hj⟩

/-- Index of an independent column, numbered by the count of earlier selected columns. -/
noncomputable def colBasisIdx (B : Matrix (Fin m) (Fin n) D) (j : Fin (rightRank B)) : Fin n :=
  ⟨rankPivotIdx (colPrefixRank B) n j.val, firstIdx_lt_iff.mpr
    (colPivot_search B le_rfl (by
      rw [colPrefixRank, colPrefixSpan_full B]
      exact j.isLt))⟩

/-- A column was selected precisely when it increased the prefix rank. -/
theorem colBasisIdx_mem_range (B : Matrix (Fin m) (Fin n) D) (i : Fin n) :
    i ∈ Set.range (colBasisIdx B) ↔ colPrefixRank B i.val < colPrefixRank B (i.val + 1) := by
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨h₁, h₂⟩ := firstIdx_spec (colBasisIdx B j).isLt
    exact h₁.symm ▸ h₂
  · intro h
    have hN : colPrefixRank B n = rightRank B := by
      rw [colPrefixRank, colPrefixSpan_full, rightRank]
    have hBnd := colPrefixRank_mono B (show i.val + 1 ≤ n by omega)
    let j : Fin (rightRank B) := ⟨colPrefixRank B i, h.trans_le (hN ▸ hBnd)⟩
    refine ⟨j, Fin.ext ?_⟩
    change rankPivotIdx (colPrefixRank B) n (colPrefixRank B i.val) = i.val
    apply FPLinearAlgebra.firstIdx_eq_of i.isLt.le
    · intro u hu htest
      have hm := colPrefixRank_mono B (show u + 1 ≤ i.val by omega)
      exact (not_lt_of_ge hm) htest.2
    · exact fun _ => ⟨rfl, h⟩

/-- The selected submatrix spans the original column space. -/
theorem colBasis_range (B : Matrix (Fin m) (Fin n) D) :
    LinearMap.range (mulVecRight (B.submatrix id (colBasisIdx B))) =
      LinearMap.range (mulVecRight B) := by
  rw [← colPrefixSpan_full B, range_mulVecRight_eq_span]
  let S := Submodule.span Dᵐᵒᵖ (Set.range fun j i => B i (colBasisIdx B j))
  change S = colPrefixSpan B n
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro z ⟨j, rfl⟩
    exact Submodule.subset_span ⟨colBasisIdx B j, (colBasisIdx B j).isLt, rfl⟩
  · suffices hh : ∀ t ≤ n, colPrefixSpan B t ≤ S from hh n le_rfl
    intro t ht
    induction t with
    | zero => simp [colPrefixSpan]
    | succ t ih =>
      let i : Fin n := ⟨t, by omega⟩
      rw [show t + 1 = i.val + 1 from rfl, colPrefixSpan_succ]
      have hprev := ih (by omega)
      by_cases h : colPrefixRank B t < colPrefixRank B (t + 1)
      · refine sup_le hprev (Submodule.span_singleton_le_iff_mem _ _ |>.mpr ?_)
        obtain ⟨j, hj⟩ := (colBasisIdx_mem_range B i).mpr h
        exact Submodule.subset_span ⟨j, congrArg (fun a => B.col a) hj⟩
      · have hle : colPrefixSpan B t ≤ colPrefixSpan B (t + 1) :=
          Submodule.span_mono (Set.image_mono fun _ hu => hu.trans (Nat.lt_succ_self t))
        have he : colPrefixSpan B t = colPrefixSpan B (t + 1) := by
          by_contra hn
          exact h (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hn))
        rw [← colPrefixSpan_succ B i, ← he]
        exact hprev

/-- The selected matrix has rank equal to its number of columns. -/
theorem colBasis_full (B : Matrix (Fin m) (Fin n) D) :
    rightRank (B.submatrix id (colBasisIdx B)) = rightRank B := by
  exact congrArg (fun X : Submodule Dᵐᵒᵖ (Fin m → D) => finrank Dᵐᵒᵖ X) (colBasis_range B)

end Counting.OptFP

