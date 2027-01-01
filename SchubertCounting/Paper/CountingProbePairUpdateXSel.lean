module

public import SchubertCounting.Paper.CountingProbePairUpdateXPencil

/-! # Selection matrices (proof of Proposition 8.35)

The constant matrices `P`, `Q`, `η` in the applications of Lemma 8.31 in the proof of
Proposition 8.35 are built from coordinate vectors: `Id_t ⊗ e_i^T` selects the rows `(r, i)`,
`e_c ⊗ Id_{h_X}` the columns `(c, x)`, and `e_c ⊗ e_j` one column. Here `rowSel f a` has the
entry `a` in row `r`, column `f r`, and `colSel g` the entry `1` in row `g k`, column `k`;
products with them, and with their copies `⊗ Id_q`, pick out entries.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve

noncomputable section

variable {R : Type*} [DivisionRing R] {t d n q : ℕ}

/-- **The row selection** with entry `a` at `(r, f r)`. -/
def rowSel (f : Fin t → Fin d) (a : R) : Matrix (Fin t) (Fin d) R :=
  Matrix.of fun r z => if z = f r then a else 0

/-- **The column selection** with entry `1` at `(g k, k)`. -/
def colSel (g : Fin n → Fin d) : Matrix (Fin d) (Fin n) R :=
  Matrix.of fun z k => if z = g k then 1 else 0

/-- Selecting rows and columns picks out an entry. -/
theorem rowSel_mul_mul_colSel (f : Fin t → Fin d) (a : R) (Z : Matrix (Fin d) (Fin d) R)
    (g : Fin n → Fin d) (r : Fin t) (k : Fin n) :
    (rowSel f a * Z * colSel g : Matrix (Fin t) (Fin n) R) r k = a * Z (f r) (g k) := by
  simp [Matrix.mul_apply, rowSel, colSel, ite_mul, mul_ite, Finset.sum_ite_eq']

/-- Selecting rows and one column picks out an entry. -/
theorem rowSel_mul_mulVec_single (f : Fin t → Fin d) (a : R) (Z : Matrix (Fin d) (Fin d) R)
    (z₀ : Fin d) : (rowSel f a * Z) *ᵥ Pi.single z₀ 1 = fun r => a * Z (f r) z₀ := by
  funext r
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, rowSel, Pi.single_apply,
    ite_mul, Finset.sum_ite_eq']

/-- Selecting one row and columns picks out an entry. -/
theorem single_vecMul_vecMul_colSel (z₀ : Fin d) (a : R) (Z : Matrix (Fin d) (Fin d) R)
    (g : Fin n → Fin d) : (Pi.single z₀ a ᵥ* Z) ᵥ* colSel g = fun k => a * Z z₀ (g k) := by
  funext k
  simp [Matrix.vecMul, dotProduct, colSel, Pi.single_apply, mul_ite, ite_mul,
    Finset.sum_ite_eq']

/-- The same for the copies `⊗ Id_q`. -/
theorem rk_rowSel_mul_mul_colSel (f : Fin t → Fin d) (a : R)
    (Z : Matrix (Fin d × Fin q) (Fin d × Fin q) R) (g : Fin n → Fin d) (r : Fin t) (u : Fin q)
    (k : Fin n) (w : Fin q) :
    (rankKronR (rowSel f a) * Z * rankKronR (colSel g) : Matrix (Fin t × Fin q) (Fin n × Fin q) R)
      (r, u) (k, w) = a * Z (f r, u) (g k, w) := by
  simp [Matrix.mul_apply, rankKronR, rowSel, colSel, Fintype.sum_prod_type,
    ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]

/-- The same for the copies, with one column `e_{z₀} ⊗ Id_q`. -/
theorem rk_rowSel_mul_mul_repeatCol (f : Fin t → Fin d) (a : R)
    (Z : Matrix (Fin d × Fin q) (Fin d × Fin q) R) (z₀ : Fin d) (r : Fin t) (u v : Fin q) :
    (rankKronR (rowSel f a) * Z * repeatCol (Pi.single z₀ (1 : R)) :
      Matrix (Fin t × Fin q) (Fin q) R) (r, u) v = a * Z (f r, u) (z₀, v) := by
  simp [Matrix.mul_apply, rankKronR, rowSel, repeatCol, Pi.single_apply, Fintype.sum_prod_type,
    ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]

/-- The same for the copies, with one row `e_{z₀}^T ⊗ Id_q`. -/
theorem repeatRow_mul_mul_rk_colSel (z₀ : Fin d) (a : R)
    (Z : Matrix (Fin d × Fin q) (Fin d × Fin q) R) (g : Fin n → Fin d) (u : Fin q) (k : Fin n)
    (w : Fin q) :
    (repeatRow (Pi.single z₀ a) * Z * rankKronR (colSel g) : Matrix (Fin q) (Fin n × Fin q) R)
      u (k, w) = a * Z (z₀, u) (g k, w) := by
  simp [Matrix.mul_apply, rankKronR, colSel, repeatRow, Pi.single_apply, Fintype.sum_prod_type,
    ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]

variable {S : Type*} [DivisionRing S]

/-- A ring homomorphism maps a row selection to a row selection. -/
theorem rowSel_map (φ : R →+* S) (f : Fin t → Fin d) (a : R) :
    (rowSel f a).map φ = rowSel f (φ a) := by
  refine Matrix.ext fun r z => ?_
  simp only [rowSel, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- A ring homomorphism maps a column selection to a column selection. -/
theorem colSel_map (φ : R →+* S) (g : Fin n → Fin d) :
    (colSel g).map φ = (colSel g : Matrix (Fin d) (Fin n) S) := by
  refine Matrix.ext fun z k => ?_
  simp only [colSel, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- A ring homomorphism maps a coordinate vector to a coordinate vector. -/
theorem single_map (φ : R →+* S) (z₀ : Fin d) (a : R) :
    (fun z => φ ((Pi.single z₀ a : Fin d → R) z)) = Pi.single z₀ (φ a) := by
  funext z
  by_cases hz : z = z₀
  · subst hz
    simp
  · simp [hz]

end

end Counting.ProbePair
