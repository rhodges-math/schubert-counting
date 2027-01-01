module

public import SchubertCounting.Paper.CountingFixedJoinProductReadbackAssembly

/-! # The first-list product solve from its specialized Laurent congruences -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix

variable {E : Type} [Field E] [DecidableEq E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {hX hY N : ℕ}

/-- Exact Laurent values at all pairs of table points. -/
abbrev ProductLaurentTables (ι κ : Type*) (E : Type) [Field E] (hX hY : ℕ) :=
  ∀ p : JoinPoint ι × JoinPoint κ,
    Matrix (ProductJoinIndex hX hY p) (ProductJoinIndex hX hY p) (Laur E)

/-- The coefficient data stored by the product solver. -/
def productLaurentWindows (N : ℕ) (O : ProductLaurentTables ι κ E hX hY) :
    ProductJoinTables ι κ E hX hY N :=
  fun p => truncColumns N (O p)

/-- The base first-factor slice at a fixed second-list point. -/
def xLaurentBase (O : ProductLaurentTables ι κ E hX hY) (y : JoinPoint κ) :
    Matrix (Fin hX × y.Index hY) (Fin hX × y.Index hY) (Laur E) :=
  O (.base, y)

/-- The upper output blocks of the individual first-factor joins. -/
def xLaurentIndividual (O : ProductLaurentTables ι κ E hX hY) (y : JoinPoint κ) (i : ι) :
    Matrix (Fin hX × y.Index hY) (Fin hX × y.Index hY) (Laur E) :=
  (O (.individual i, y)).submatrix (fun j => (Sum.inl j.1, j.2)) (fun j => (Sum.inr j.1, j.2))

/-- The upper output block of the simultaneous first-factor join. -/
def xLaurentSimultaneous (O : ProductLaurentTables ι κ E hX hY) (y : JoinPoint κ) :
    Matrix (Fin hX × y.Index hY) (Fin hX × y.Index hY) (Laur E) :=
  (O (.simultaneous, y)).submatrix (fun j => (Sum.inl j.1, j.2)) (fun j => (Sum.inr j.1, j.2))

end Counting.FixedJoin
