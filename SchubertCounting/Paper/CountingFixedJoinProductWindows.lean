module

public import SchubertCounting.Paper.CountingJoinCongruenceFinite
public import SchubertCounting.Paper.CountingLatticeFinite

/-! # Product coefficient tables at the base and both kinds of constant joins -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix

/-- A point of the table is the base, a single-letter join, or the simultaneous join. -/
inductive JoinPoint (ι : Type*)
  | base
  | individual (i : ι)
  | simultaneous

/-- The matrix size at each table point. -/
def JoinPoint.size {ι : Type*} (h : ℕ) : JoinPoint ι → ℕ
  | .base => h
  | .individual _ | .simultaneous => h + h

/-- Use the direct sum indices at the joins. -/
def JoinPoint.Index {ι : Type*} (h : ℕ) : JoinPoint ι → Type
  | .base => Fin h
  | .individual _ | .simultaneous => Fin h ⊕ Fin h

/-- The index set at a join point is finite. -/
instance {ι : Type*} (h : ℕ) (p : JoinPoint ι) : Fintype (p.Index h) := by
  cases p <;> unfold JoinPoint.Index <;> infer_instance

/-- The index set at a join point has decidable equality. -/
instance {ι : Type*} (h : ℕ) (p : JoinPoint ι) : DecidableEq (p.Index h) := by
  cases p <;> unfold JoinPoint.Index <;> infer_instance

/-- The ordered enumeration keeps the two joined copies in their original order. -/
def JoinPoint.finIndex {ι : Type*} (h : ℕ) (p : JoinPoint ι) : Fin (p.size h) ≃ p.Index h :=
  match p with
  | .base => Equiv.refl _
  | .individual _ | .simultaneous => finSumFinEquiv.symm

/-- Constant tuple at the specified table point. -/
def joinPointTuple {ι E : Type*} [Field E] [DecidableEq ι] {h : ℕ}
    (T : ι → Matrix (Fin h) (Fin h) E) (e : Fin h) :
    (p : JoinPoint ι) → Option ι → Matrix (p.Index h) (p.Index h) E
  | .base => optLetter T
  | .individual i => fun l =>
      fromBlocks (optLetter T l) (l.elim 0 (individual i e)) 0 (optLetter T l)
  | .simultaneous => fun l =>
      fromBlocks (optLetter T l) (simultaneous T e l) 0 (optLetter T l)

variable {ι κ : Type*} {E : Type} {hX hY N : ℕ}

/-- The output matrix indices at a pair of table points. -/
abbrev ProductJoinIndex (hX hY : ℕ) (p : JoinPoint ι × JoinPoint κ) :=
  p.1.Index hX × p.2.Index hY

/-- The normalized windows at all pairs, including the larger joins. -/
abbrev ProductJoinTables (ι κ : Type*) (E : Type) (hX hY N : ℕ) :=
  ∀ p : JoinPoint ι × JoinPoint κ,
    Matrix (ProductJoinIndex hX hY p × Fin N) (ProductJoinIndex hX hY p) E

/-- The second list updates each output entry for a fixed first-list point. -/
def yJoinWindows (T : ProductJoinTables ι κ E hX hY N) (x : JoinPoint ι)
    (p q : x.Index hX) : StoredJoinWindows κ E N hY where
  base i j := T (x, .base) ((p, i.1), i.2) (q, j)
  individual l i j := T (x, .individual l) ((p, Sum.inl i.1), i.2) (q, Sum.inr j)
  simultaneous i j := T (x, .simultaneous) ((p, Sum.inl i.1), i.2) (q, Sum.inr j)

/-- In the first-list update, each coefficient is a matrix on the passive second factor. -/
def xJoinWindows (T : ProductJoinTables ι κ E hX hY N) (y : JoinPoint κ) :
    StoredJoinWindows ι (Matrix (y.Index hY) (y.Index hY) E) N hX where
  base i j a b := T (.base, y) ((i.1, a), i.2) (j, b)
  individual l i j a b := T (.individual l, y) ((Sum.inl i.1, a), i.2) (Sum.inr j, b)
  simultaneous i j a b := T (.simultaneous, y) ((Sum.inl i.1, a), i.2) (Sum.inr j, b)

end Counting.FixedJoin
