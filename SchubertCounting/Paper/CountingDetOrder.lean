module

public import SchubertCounting.Paper.CountingRankOrdProd

/-!
# Determinant order of a Laurent matrix

An invertible square has the order of its integral diagonal form. A singular
square has infinite order. This is the order compared with normalized tensor
substitutions in the determinant-order theorem.
-/

@[expose] public section

namespace Counting

variable {D ι : Type*} [DivisionRing D] [Fintype ι] [DecidableEq ι]

/-- The determinant order, with infinity for a singular square. -/
noncomputable def detOrder (A : Matrix ι ι (Laur D)) : WithTop ℤ := by
  classical
  exact if h : ∃ a, IsOrdDet A a then (Classical.choose h : ℤ) else ⊤

/-- A diagonal-form certificate gives the finite determinant order. -/
theorem detOrder_eq_finite {A : Matrix ι ι (Laur D)} {a : ℤ} (h : IsOrdDet A a) :
    detOrder A = a := by
  classical
  let ha : ∃ b, IsOrdDet A b := ⟨a, h⟩
  rw [detOrder, dite_eq_left ha]
  exact congrArg (fun j : ℤ => (j : WithTop ℤ)) (isOrdDet_unique (Classical.choose_spec ha) h)

/-- Infinite order is equivalent to singularity. -/
theorem detOrder_eq_top_iff {A : Matrix ι ι (Laur D)} :
    detOrder A = ⊤ ↔ ¬ IsUnit A := by
  classical
  by_cases h : IsUnit A
  · obtain ⟨a, ha⟩ := exists_isOrdDet h
    simp [detOrder_eq_finite ha, h]
  · have hn : ¬ ∃ a, IsOrdDet A a := fun ⟨_, ha⟩ => h ha.isUnit
    simp [detOrder, hn, h]

/-- An integral square with integral inverse has determinant order zero. -/
theorem detOrder_eq_zero_of_intUnit {A : Matrix ι ι (Laur D)} (h : IsIntUnit A) :
    detOrder A = 0 := detOrder_eq_finite h.isOrdDet

/-- Determinant order is additive on products of full squares. -/
theorem detOrder_mul {A B : Matrix ι ι (Laur D)} (hA : IsUnit A) (hB : IsUnit B) :
    detOrder (A * B) = detOrder A + detOrder B := by
  obtain ⟨a, ha⟩ := exists_isOrdDet hA
  obtain ⟨b, hb⟩ := exists_isOrdDet hB
  rw [detOrder_eq_finite (ha.mul hb), detOrder_eq_finite ha, detOrder_eq_finite hb]
  rfl

end Counting
