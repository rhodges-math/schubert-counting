module

public import SchubertCounting.Paper.CountingFPOptEchelonRank
public import SchubertCounting.FPLinearAlgebra.GaussJordanEchelon
public import SchubertCounting.LinearProgramming.Vectors.Search

/-!
# First independent rows and reduced column echelon form

Enumerate the rank increases in order and let `I` be the selected rows. They span each
prefix, and full column rank makes `B_{I,*}` invertible. Multiplying by its inverse on the
right gives an identity minor on `I` and zeros above each corresponding pivot.
-/

@[expose] public section

namespace Counting.OptFP

open Matrix Module SkewFields LinearProgramming

/-- Row at which the prefix rank increases from `j`. -/
def rankPivotIdx (rank : ℕ → ℕ) (n j : ℕ) : ℕ :=
  firstIdx (fun i => rank i = j ∧ j < rank (i + 1)) n

variable {D : Type*} [DivisionRing D] {n k : ℕ}

private theorem exists_prefix_jump (B : Matrix (Fin n) (Fin k) D) {t j : ℕ}
    (ht : t ≤ n) (hj : j < rowPrefixRank B t) :
    ∃ i < t, rowPrefixRank B i = j ∧ j < rowPrefixRank B (i + 1) := by
  induction t with
  | zero => rw [rowPrefixRank_zero] at hj; omega
  | succ t ih =>
    by_cases h : j < rowPrefixRank B t
    · obtain ⟨i, hi, hc⟩ := ih (by omega) h
      exact ⟨i, by omega, hc⟩
    · have hstep := rowPrefixRank_step B ⟨t, by omega⟩
      change rowPrefixRank B (t + 1) ≤ rowPrefixRank B t + 1 at hstep
      exact ⟨t, by omega, by omega, hj⟩

/-- For `j` below the rank, the pivot row `rankPivotIdx` is a row at which the prefix rank increases
from `j`. -/
theorem rankPivotIdx_spec (B : Matrix (Fin n) (Fin k) D) {j : ℕ}
    (hj : j < rowPrefixRank B n) :
    let i := rankPivotIdx (rowPrefixRank B) n j
    i < n ∧ rowPrefixRank B i = j ∧ j < rowPrefixRank B (i + 1) := by
  have hi : rankPivotIdx (rowPrefixRank B) n j < n :=
    firstIdx_lt_iff.mpr (exists_prefix_jump B le_rfl hj)
  exact ⟨hi, firstIdx_spec hi⟩

/-- The selected rows of a full-column-rank matrix, sorted by row index. -/
noncomputable def echelonRows (B : Matrix (Fin n) (Fin k) D)
    (hB : rightRank B = k) (j : Fin k) : Fin n :=
  ⟨rankPivotIdx (rowPrefixRank B) n j.val,
      (rankPivotIdx_spec B (by rw [rowPrefixRank_full, hB]; exact j.isLt)).1⟩

/-- Exactly `j` rank increases precede pivot `j`, and that row increases the rank. -/
theorem echelonRows_spec (B : Matrix (Fin n) (Fin k) D) (hB : rightRank B = k) (j : Fin k) :
    rowPrefixRank B (echelonRows B hB j).val = j.val ∧
      j.val < rowPrefixRank B ((echelonRows B hB j).val + 1) :=
  (rankPivotIdx_spec B (by rw [rowPrefixRank_full, hB]; exact j.isLt)).2

/-- Pivots are returned in strictly increasing row order. -/
theorem echelonRows_strictMono (B : Matrix (Fin n) (Fin k) D) (hB : rightRank B = k) :
    StrictMono (echelonRows B hB) := by
  intro i j h
  apply lt_of_not_ge
  intro h'
  have hc := rowPrefixRank_mono B (show (echelonRows B hB j).val ≤
    (echelonRows B hB i).val from h')
  rw [(echelonRows_spec B hB j).1, (echelonRows_spec B hB i).1] at hc
  exact (not_le_of_gt h) hc

/-- The selected rows are exactly those at which the prefix rank increases. -/
theorem mem_range_echelonRows (B : Matrix (Fin n) (Fin k) D) (hB : rightRank B = k)
    (i : Fin n) :
    i ∈ Set.range (echelonRows B hB) ↔ rowPrefixRank B i.val < rowPrefixRank B (i.val + 1) := by
  constructor
  · rintro ⟨j, rfl⟩
    rw [(echelonRows_spec B hB j).1]
    exact (echelonRows_spec B hB j).2
  · intro h
    have hle : rowPrefixRank B (i.val + 1) ≤ k :=
      (rowPrefixRank_mono B (show i.val + 1 ≤ n by omega)).trans
        ((rowPrefixRank_full B).trans hB).le
    let j : Fin k := ⟨rowPrefixRank B i.val, h.trans_le hle⟩
    refine ⟨j, Fin.ext ?_⟩
    change rankPivotIdx (rowPrefixRank B) n (rowPrefixRank B i.val) = i.val
    apply FPLinearAlgebra.firstIdx_eq_of i.isLt.le
    · intro q hq htest
      have hmono := rowPrefixRank_mono B (show q + 1 ≤ i.val by omega)
      exact (not_lt_of_ge hmono) htest.2
    · exact fun _ => ⟨rfl, h⟩

/-- The selected pivot rows in each prefix span precisely the rows in that prefix. -/
theorem rowPrefixSpan_echelonRows (B : Matrix (Fin n) (Fin k) D) (hB : rightRank B = k)
    {t : ℕ} (ht : t ≤ n) :
    rowPrefixSpan B t = Submodule.span D
      (B.row '' {i | i.val < t ∧ i ∈ Set.range (echelonRows B hB)}) := by
  let spans (u : ℕ) := Submodule.span D
    (B.row '' {i | i.val < u ∧ i ∈ Set.range (echelonRows B hB)})
  change rowPrefixSpan B t = spans t
  have hmono : Monotone spans := fun _ _ h =>
    Submodule.span_mono (Set.image_mono fun _ hi => ⟨hi.1.trans_le h, hi.2⟩)
  have hle (u : ℕ) : spans u ≤ rowPrefixSpan B u :=
    Submodule.span_mono (Set.image_mono fun _ hi => hi.1)
  induction t with
  | zero => simp [rowPrefixSpan, spans]
  | succ t ih =>
    let i : Fin n := ⟨t, by omega⟩
    have he : rowPrefixSpan B (t + 1) = rowPrefixSpan B t ⊔ D ∙ B.row i :=
      rowPrefixSpan_succ B i
    have hprev : rowPrefixSpan B t ≤ spans (t + 1) := by
      rw [ih (by omega)]
      exact hmono (Nat.le_succ _)
    refine le_antisymm ?_ (hle _)
    rw [he]
    refine sup_le hprev ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    by_cases hi : i ∈ Set.range (echelonRows B hB)
    · exact Submodule.subset_span ⟨i, ⟨Nat.lt_succ_self t, hi⟩, rfl⟩
    · apply hprev
      by_contra hnot
      exact hi ((mem_range_echelonRows B hB i).2 ((rowPrefixRank_jump_iff B i).2 hnot))

/-- The minor on the first independent rows is invertible. -/
theorem echelonRows_isUnit (B : Matrix (Fin n) (Fin k) D) (hB : rightRank B = k) :
    IsUnit (B.submatrix (echelonRows B hB) id) := by
  refine (isUnit_iff_mulVec_eq_zero _).mpr fun x hx => ?_
  have hxB : x ∈ rightKer B := by
    refine mem_rightKer.mpr (funext fun i => ?_)
    change dotProduct (B.row i) x = 0
    have hi : B.row i ∈ rowPrefixSpan B n := Submodule.subset_span ⟨i, i.isLt, rfl⟩
    rw [rowPrefixSpan_echelonRows B hB le_rfl] at hi
    refine rowEval_zero_of_mem_span hi fun row hrow => ?_
    obtain ⟨j, rfl⟩ := hrow.2
    exact congrFun hx j
  have hnull := rightRank_add_rightNullity B
  simp only [hB, Fintype.card_fin, rightNullity] at hnull
  have hker : rightKer B = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  simpa only [hker, Submodule.mem_bot] using hxB

/-- Multiplying by the inverse minor makes the chosen rows the identity. -/
theorem echelonRows_identity (B : Matrix (Fin n) (Fin k) D) (hB : rightRank B = k)
    {inv : Matrix (Fin k) (Fin k) D} (hinv : B.submatrix (echelonRows B hB) id * inv = 1) :
    (B * inv).submatrix (echelonRows B hB) id = 1 :=
  hinv

/-- In the normalized basis, the entries above each pivot vanish. -/
theorem echelonRows_zero (B : Matrix (Fin n) (Fin k) D) (hB : rightRank B = k)
    {inv : Matrix (Fin k) (Fin k) D} (hinv : B.submatrix (echelonRows B hB) id * inv = 1)
    {i : Fin n} {j : Fin k} (hi : i < echelonRows B hB j) : (B * inv) i j = 0 := by
  let x := inv.col j
  change dotProduct (B.row i) x = 0
  have hv : B.row i ∈ rowPrefixSpan B (echelonRows B hB j).val :=
    Submodule.subset_span ⟨i, hi, rfl⟩
  rw [rowPrefixSpan_echelonRows B hB (echelonRows B hB j).isLt.le] at hv
  refine rowEval_zero_of_mem_span hv fun r hr => ?_
  obtain ⟨l, rfl⟩ := hr.2
  have hl : l ≠ j := by
    intro he
    subst l
    exact lt_irrefl _ hr.1
  have hz := congrArg (fun M : Matrix (Fin k) (Fin k) D => M l j) hinv
  change dotProduct (B.row (echelonRows B hB l)) x = (1 : Matrix (Fin k) (Fin k) D) l j at hz
  rwa [Matrix.one_apply_ne hl] at hz

end Counting.OptFP
