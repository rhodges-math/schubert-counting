module

public import SchubertCounting.Paper.CountingSpanClear
public import Mathlib.LinearAlgebra.Span.Defs

/-! # One row elimination step

Adjoining a row to the preceding space adds the leading column of its cleared representative.
The updated projection can be computed from the old projection by clearing that new column.
-/

@[expose] public section

namespace Counting

variable {ι K : Type*} [LinearOrder ι] [DivisionRing K]

/-- Multiplying a row by a nonzero scalar preserves its leading column. -/
theorem RowBegins.smul {x : ι → K} {a : ι} (h : RowBegins x a) {c : K} (hc : c ≠ 0) :
    RowBegins (c • x) a := by
  exact ⟨mul_ne_zero hc h.1, fun j hj => by simp [h.2 j hj]⟩

/-- If the two leading columns differ, the earlier column is the leading column of the sum. -/
theorem RowBegins.add_of_lt {x y : ι → K} {a b : ι} (hx : RowBegins x a)
    (hy : RowBegins y b) (hab : a < b) : RowBegins (x + y) a := by
  refine ⟨?_, fun j hj => ?_⟩
  · simpa [hy.2 a hab] using hx.1
  · simp [hx.2 j hj, hy.2 j (hj.trans hab)]

variable [Fintype ι] {W : Submodule K (ι → K)}

/-- The new pivot set after adjoining a cleared row is the old set with one additional column. -/
theorem columnPivot_sup_span {r : ι → K} {a j : ι} (hr : RowBegins r a)
    (hclear : ∀ j, ColumnPivot W j → r j = 0) :
    ColumnPivot (W ⊔ Submodule.span K {r}) j ↔ ColumnPivot W j ∨ j = a := by
  constructor
  · rintro ⟨x, hx, hxj⟩
    obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    subst x
    by_cases hc : c = 0
    · exact Or.inl ⟨u, hu, by simpa [hc] using hxj⟩
    have hcr := hr.smul hc
    by_cases hz : u = 0
    · exact Or.inr ((by simpa [hz] using hxj : RowBegins (c • r) j).unique hcr)
    obtain ⟨b, hb⟩ := exists_rowBegins hz
    have hbp : ColumnPivot W b := ⟨u, hu, hb⟩
    have hne : a ≠ b := fun e => hr.1 (hclear _ (e.symm ▸ hbp))
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inr (hxj.unique (by simpa [add_comm] using hcr.add_of_lt hb h))
    · have hj := hxj.unique (hb.add_of_lt hcr h)
      exact Or.inl (hj.symm ▸ hbp)
  · rintro (⟨x, hx, hj⟩ | rfl)
    · exact ⟨x, Submodule.mem_sup_left hx, hj⟩
    · exact ⟨r, Submodule.mem_sup_right (Submodule.mem_span_singleton_self r), hr⟩

/-- Adjoining a row to the preceding space gives the same space as adjoining its cleared form. -/
theorem sup_span_clearRow (W : Submodule K (ι → K)) (r : ι → K) :
    W ⊔ Submodule.span K {clearRow W r} = W ⊔ Submodule.span K {r} := by
  have h := (clearRow_spec W r).1
  apply le_antisymm
  · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    intro x hx
    obtain rfl : x = clearRow W r := Set.mem_singleton_iff.mp hx
    have hr : r ∈ W ⊔ Submodule.span K {r} :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self r)
    have hw : r - clearRow W r ∈ W ⊔ Submodule.span K {r} := Submodule.mem_sup_left h
    simpa using (W ⊔ Submodule.span K {r}).sub_mem hr hw
  · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    have hr : clearRow W r ∈ W ⊔ Submodule.span K {clearRow W r} :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have hw : r - clearRow W r ∈ W ⊔ Submodule.span K {clearRow W r} :=
      Submodule.mem_sup_left h
    simpa using (W ⊔ Submodule.span K {clearRow W r}).add_mem hw hr

/-- The projection for an enlarged space subtracts a multiple of the cleared new row. -/
theorem clearRow_sup_span {r : ι → K} {a : ι} (hr : RowBegins (clearRow W r) a) (s : ι → K) :
    clearRow (W ⊔ Submodule.span K {r}) s =
      clearRow W s - (clearRow W s a * (clearRow W r a)⁻¹) • clearRow W r := by
  rw [← sup_span_clearRow W r]
  let c := clearRow W s a * (clearRow W r a)⁻¹
  let Wr := W ⊔ Submodule.span K {clearRow W r}
  apply clearSpec_unique (clearRow_spec Wr s)
  refine ⟨?_, fun j hj => ?_⟩
  · have hw : s - clearRow W s ∈ Wr := Submodule.mem_sup_left (clearRow_spec W s).1
    have hc : clearRow W r ∈ Wr :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    change s - (clearRow W s - c • clearRow W r) ∈ Wr
    convert Wr.add_mem hw (Wr.smul_mem c hc) using 1; abel
  · rcases (columnPivot_sup_span hr (clearRow_spec W r).2).mp hj with hp | rfl
    · simp [(clearRow_spec W s).2 j hp, (clearRow_spec W r).2 j hp]
    · simp [Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hr.1]

end Counting
