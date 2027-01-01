module

public import SchubertCounting.Paper.CountingLatticeDetBound

/-! # The refined order for the determinant bound

Keep the central variables independent and order their monomials first by integer cost and then
by the original independent values. For a nonzero cost vector this refined order can be
represented in lexicographic `ℚ^N`. In the refined order the `μ_e` have independent values by
the invertible transformation in (2.37), and these values satisfy (2.46).

The refined value of a position `e` is `refineVal c ω e = (c e, ω e) ∈ ℚ^{1+N}`, the integer
cost `c e` of `μ_e` followed by its original value: comparing refined values compares costs first
and then values, lexicographically. Appending the cost row keeps the values independent,
so no row needs to be discarded. Strict Monge costs give strictly Monge refined values. For the
costs `c = muWt κ τ` of the `μ_e`, the parameter values of a label are refined in the same way:
`W' = (κ, W)`.
-/

@[expose] public section

namespace Counting

open Matrix MvPolynomial

variable {n b : ℕ}

/-- **The refined values**: the integer cost `c e` followed by the value `ω e`. -/
def refineVal (c : LowerPos n → ℤ) (ω : LowerPos n → Fin b → ℚ) : LowerPos n → Fin (b + 1) → ℚ :=
  fun e => Fin.cons (c e : ℚ) (ω e)

/-- A lexicographic comparison decided by the first coordinate. -/
theorem toLex_lt_of_head_lt {x y : Fin (b + 1) → ℚ} (h : x 0 < y 0) : toLex x < toLex y :=
  ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h⟩

variable {a a' z : Equiv.Perm (Fin n)} {L : Label n (numParams a a' z)}

/-- The cost of `μ_j` at an anchor is the cost of `t_j`. -/
theorem muWt_of_anchor (hL : L.IsLabel z) (κ : Fin (numParams a a' z) → ℤ) (τ : LowerPos n → ℤ)
    {e : LowerPos n} (he : L.anchor e = e) : muWt a a' z L κ τ e = τ e := by
  simp [muWt, he, hL.row_anchor e he]

/-- `μ_e = t_{j(e)} q^{α_e}`: its cost is that of `μ_{j(e)}` plus `α_e κ`. -/
theorem muWt_eq (hL : L.IsLabel z) (κ : Fin (numParams a a' z) → ℤ) (τ : LowerPos n → ℤ)
    (e : LowerPos n) :
    muWt a a' z L κ τ e = muWt a a' z L κ τ (L.anchor e) + ∑ i, L.row e i * κ i := by
  rw [muWt_of_anchor hL κ τ (hL.anchor_anchor e)]
  simp [muWt]

end Counting
