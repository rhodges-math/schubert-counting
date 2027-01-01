module

public import SchubertCounting.Paper.CountingLabelPositions
public import Mathlib.Data.List.FinRange

/-! # The order of the basis positions in the full insertion tensor -/

@[expose] public section

namespace Counting

variable {n : ℕ}

/-- Reindex a position into the leading square of the next matrix size. -/
def insertionCastPos (e : LowerPos n) : LowerPos (n + 1) :=
  LowerPos.mk e.row.castSucc e.col.castSucc e.col_le_row

/-- A position in the last strictly lower row, read from right to left. -/
def insertionLastPos (j : Fin n) : LowerPos (n + 1) :=
  LowerPos.mk (Fin.last n) j.rev.castSucc (Fin.castSucc_lt_last _).le

/-- The diagonal position in a given row. -/
def insertionDiagPos (j : Fin n) : LowerPos n :=
  LowerPos.mk j j le_rfl

/-- The order of the omitted parameters in the full reversing word. -/
def fullInsertionPositions : (n : ℕ) → List (LowerPos n)
  | 0 => []
  | n + 1 => (fullInsertionPositions n).map insertionCastPos ++ List.ofFn insertionLastPos

/-- The matrix positions of the insertion basis, with the diagonal placed last. -/
def fullInsertionBasisPositions (n : ℕ) : List (LowerPos n) :=
  fullInsertionPositions n ++ List.ofFn insertionDiagPos

/-- Embedding a position into the leading square is injective. -/
theorem insertionCastPos_injective : Function.Injective (insertionCastPos (n := n)) := by
  intro x y h
  exact LowerPos.ext (Fin.castSucc_injective _ (congrArg LowerPos.row h))
    (Fin.castSucc_injective _ (congrArg LowerPos.col h))

/-- The reversed enumeration of the last strictly lower row is injective. -/
theorem insertionLastPos_injective : Function.Injective (insertionLastPos (n := n)) := by
  intro x y h
  exact Fin.rev_injective (Fin.castSucc_injective _ (congrArg LowerPos.col h))

/-- The diagonal positions have distinct rows. -/
theorem insertionDiagPos_injective : Function.Injective (insertionDiagPos (n := n)) :=
  fun _ _ h => congrArg LowerPos.row h

/-- The full insertion visits every strictly lower position and no diagonal position. -/
theorem mem_fullInsertionPositions {e : LowerPos n} :
    e ∈ fullInsertionPositions n ↔ e.col < e.row := by
  induction n with
  | zero => exact e.row.elim0
  | succ n ih =>
    simp only [fullInsertionPositions, List.mem_append, List.mem_map, List.mem_ofFn]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨j, rfl⟩)
      · exact ih.mp hx
      · exact Fin.castSucc_lt_last j.rev
    · intro h
      obtain ⟨c, hc⟩ : ∃ c : Fin n, e.col = c.castSucc := by
        rcases Fin.eq_castSucc_or_eq_last e.col with h' | h'
        · exact h'
        · exact ((not_lt_of_ge (Fin.le_last e.row)) (h' ▸ h)).elim
      rcases Fin.eq_castSucc_or_eq_last e.row with ⟨r, hr⟩ | hr
      · have hcr : c < r := by
          rw [hc, hr] at h
          exact h
        exact Or.inl ⟨LowerPos.mk r c hcr.le, ih.mpr hcr, LowerPos.ext hr.symm hc.symm⟩
      · exact Or.inr ⟨c.rev, LowerPos.ext hr.symm (by simp [insertionLastPos, hc])⟩

/-- The full insertion visits each of its positions once. -/
theorem fullInsertionPositions_nodup (n : ℕ) : (fullInsertionPositions n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    refine List.nodup_append.mpr ⟨ih.map insertionCastPos_injective,
      List.nodup_ofFn.mpr insertionLastPos_injective, ?_⟩
    rintro x hx _ hy rfl
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hy
    have hr : Fin.last n = y.row.castSucc := congrArg LowerPos.row hj
    exact (Fin.castSucc_ne_last y.row) hr.symm

/-- The appended diagonal completes the list to an enumeration of every lower position. -/
theorem mem_fullInsertionBasisPositions (e : LowerPos n) : e ∈ fullInsertionBasisPositions n := by
  rw [fullInsertionBasisPositions, List.mem_append]
  rcases lt_or_eq_of_le e.col_le_row with h | h
  · exact Or.inl (mem_fullInsertionPositions.mpr h)
  · exact Or.inr (List.mem_ofFn.mpr ⟨e.row, LowerPos.ext rfl h.symm⟩)

/-- The original diagonal appended at the end has no overlap with the strict lower entries. -/
theorem fullInsertionBasisPositions_nodup (n : ℕ) : (fullInsertionBasisPositions n).Nodup := by
  refine List.nodup_append.mpr ⟨fullInsertionPositions_nodup n,
    List.nodup_ofFn.mpr insertionDiagPos_injective, ?_⟩
  rintro x hx _ hx' rfl
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx'
  exact (lt_irrefl j) (mem_fullInsertionPositions.mp hx)

/-- Reading the insertion positions gives a bijection onto all lower positions. -/
noncomputable def fullInsertionBasisEquiv (n : ℕ) :
    Fin (fullInsertionBasisPositions n).length ≃ LowerPos n :=
  Equiv.ofBijective (fullInsertionBasisPositions n).get
    ⟨(fullInsertionBasisPositions_nodup n).injective_get, fun x =>
      List.mem_iff_get.mp (mem_fullInsertionBasisPositions x)⟩

end Counting
