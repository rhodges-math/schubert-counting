import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Fin.Basic

/-!
# Lower and allowed positions (§2.3)

* `LowerPos n`: the lower triangular positions `(i, j)`, `j ≤ i`, of an `n × n` matrix, listed
  by increasing row and then increasing column (the order `lex` of §2.3). There are `N = n(n+1)/2`
  of them (`numLower n`). Indices are zero-based (`Fin n`): the position `(i, j)`,
  `1 ≤ j ≤ i ≤ n`, of the paper is `(i - 1, j - 1)` here.
* `AllowedPos z`: the positions `(i, j)` with `i ≥ j` and `z⁻¹(i) ≤ z⁻¹(j)`, which span the
  space `𝒮` of (2.10). They index the columns of `M(q)`, listed by increasing row and then
  increasing column, as in Definition 2.15.
-/

namespace Counting

/-- The lower triangular positions `(i, j)`, `j ≤ i`, of an `n × n` matrix (row first). -/
def LowerPos (n : ℕ) : Type := {e : Fin n × Fin n // e.2 ≤ e.1}

namespace LowerPos

variable {n : ℕ}

/-- There are `N = n(n+1)/2` lower positions. -/
instance : Fintype (LowerPos n) := inferInstanceAs (Fintype {e : Fin n × Fin n // e.2 ≤ e.1})

/-- Equality of lower positions is decidable. -/
instance : DecidableEq (LowerPos n) :=
  inferInstanceAs (DecidableEq {e : Fin n × Fin n // e.2 ≤ e.1})

/-- The row of a lower position. -/
def row (e : LowerPos n) : Fin n := e.1.1

/-- The column of a lower position. -/
def col (e : LowerPos n) : Fin n := e.1.2

/-- The lower position `(i, j)`. -/
def mk (i j : Fin n) (h : j ≤ i) : LowerPos n := ⟨(i, j), h⟩

/-- The row of the position `(i, j)` is `i`. -/
@[simp] theorem row_mk (i j : Fin n) (h : j ≤ i) : (mk i j h).row = i := rfl

/-- The column of the position `(i, j)` is `j`. -/
@[simp] theorem col_mk (i j : Fin n) (h : j ≤ i) : (mk i j h).col = j := rfl

/-- The column of a lower position is at most its row. -/
theorem col_le_row (e : LowerPos n) : e.col ≤ e.row := e.2

/-- A lower position is determined by its row and column. -/
theorem ext {e e' : LowerPos n} (h₁ : e.row = e'.row) (h₂ : e.col = e'.col) : e = e' :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- Lower positions are equal iff their rows and columns are. -/
theorem ext_iff {e e' : LowerPos n} : e = e' ↔ e.row = e'.row ∧ e.col = e'.col :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => ext h.1 h.2⟩

/-- The order of §2.6: increasing row, then increasing column. -/
instance : LinearOrder (LowerPos n) :=
  LinearOrder.lift' (fun e => toLex (e.1.1.val, e.1.2.val)) fun a b h => by
    simp only [toLex_inj, Prod.mk.injEq] at h
    exact ext (Fin.ext h.1) (Fin.ext h.2)

/-- The strict order on positions: an earlier row, or the same row and an earlier column. -/
theorem lt_iff {e e' : LowerPos n} :
    e < e' ↔ e.row < e'.row ∨ (e.row = e'.row ∧ e.col < e'.col) := by
  change toLex (e.1.1.val, e.1.2.val) < toLex (e'.1.1.val, e'.1.2.val) ↔ _
  rw [Prod.Lex.toLex_lt_toLex, Fin.lt_def, Fin.lt_def, Fin.ext_iff]
  rfl

end LowerPos

/-- `N = n(n+1)/2`, the number of lower positions. -/
def numLower (n : ℕ) : ℕ := Fintype.card (LowerPos n)

/-- The positions `(i, j)` of the space `𝒮` of (2.10): `i ≥ j` and `z⁻¹(i) ≤ z⁻¹(j)`. -/
def AllowedPos {n : ℕ} (z : Equiv.Perm (Fin n)) : Type :=
  {e : LowerPos n // z.symm e.row ≤ z.symm e.col}

namespace AllowedPos

variable {n : ℕ} {z : Equiv.Perm (Fin n)}

/-- There are `m` allowed positions. -/
instance : Fintype (AllowedPos z) :=
  inferInstanceAs (Fintype {e : LowerPos n // z.symm e.row ≤ z.symm e.col})

/-- Equality of allowed positions is decidable. -/
instance : DecidableEq (AllowedPos z) :=
  inferInstanceAs (DecidableEq {e : LowerPos n // z.symm e.row ≤ z.symm e.col})

/-- The order of the columns of `M(q)` on the allowed positions: increasing row, then increasing
column. -/
instance : LinearOrder (AllowedPos z) :=
  LinearOrder.lift' (fun f => toLex (f.1.row.val, f.1.col.val)) fun a b h => by
    simp only [toLex_inj, Prod.mk.injEq] at h
    exact Subtype.ext (LowerPos.ext (Fin.ext h.1) (Fin.ext h.2))

end AllowedPos

end Counting
