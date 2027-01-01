module

public import SchubertCounting.Paper.CountingAnchorPencilCode
public import SchubertCounting.Paper.CountingAnchorPencilCosts
public import SchubertCounting.Paper.CountingFixedJoinScalarPublic

/-!
# The anchor-pencil test of Theorem 6.16

On the input `z` of a triple and a label, with `h = H₀` of Theorem 6.12 for the two lists and
the size bound `s + 1`, the test

* writes the anchor pencil of Lemma 6.10 over `𝔽₂`, its rows `ρ_p` and, for each anchor index
  `a`, the column `σ_a`;
* writes the packed costs `λ(W_i)` of Corollary 6.13;
* applies Theorem 6.12 once for each anchor index (`anchorPacket`), rejecting a singular pencil;
* accepts when `min_a {ν_min(C_{p,a}) + ω_a} = ω_p` at every nonanchor position `p`, comparing
  the packed values `λ(ν_min(C_{p,a}))` and `λ(ω_p) - λ(ω_a)` (`AtLeast`, `Attained`).
-/

@[expose] public section

namespace Counting.AnchorPencil

open Complexity LinearProgramming FPLinearAlgebra PrimeChart OrderIncidenceCode VecVer FixedJoin

noncomputable section

/-- The number of letters of the first chart. -/
def firstCount (z : List Bool) : ℕ := nPar (primeOf z) 0

/-- The number of letters of the second chart. -/
def secondCount (z : List Bool) : ℕ := nPar (primeOf z) 1

/-- The size bound handed to Theorem 6.12. -/
def sizeBound (z : List Bool) : ℕ := pencilSize (primeOf z) + 1

/-- The number of letters of the first chart is a polynomial-time unary function. -/
theorem firstCount_unary : UnaryFn firstCount := nPar_unary primeOf_mem_FP

/-- The number of letters of the second chart is a polynomial-time unary function. -/
theorem secondCount_unary : UnaryFn secondCount := nPar_unary primeOf_mem_FP

/-- The size bound is a polynomial-time unary function. -/
theorem sizeBound_unary : UnaryFn sizeBound :=
  (pencilSize_unary primeOf_mem_FP).add (UnaryFn.const 1)

local notation "Tbl" => foldedBinaryTable
local notation "hG" => firstCount_unary
local notation "hR" => secondCount_unary
local notation "hN" => sizeBound_unary

/-- **The block size** `h = H₀` of Theorem 6.12. -/
def blockSize (z : List Bool) : ℕ := productScalarH0 Tbl hG hR hN z

/-- The bound `B = s h²` on the degrees in Corollary 6.13. -/
def gaussBound (z : List Bool) : ℕ := pencilSize (primeOf z) * blockSize z * blockSize z

/-- The word width of the packed costs. -/
def costW (z : List Bool) : ℕ := costWidth (primeOf z) (gaussBound z)

/-- The packed costs of the first chart. -/
def firstCosts (z : List Bool) : List Bool :=
  (List.range (firstCount z)).flatMap fun i =>
    word (costW z) (costRead (primeOf z) (gaussBound z) i)

/-- The packed costs of the second chart. -/
def secondCosts (z : List Bool) : List Bool :=
  (List.range (secondCount z)).flatMap fun i =>
    word (costW z) (costRead (primeOf z) (gaussBound z) (firstCount z + i))

/-- **Theorem 6.12 for the column `σ_a`**, with all the rows `ρ_p`. -/
def anchorPacket (z : List Bool) (a : ℕ) : List Bool :=
  productScalarRawS Tbl hG hR hN z (pencilCode (Tbl).code z (primeOf z))
    (rowsCode (Tbl).code z (primeOf z)) (columnCode (Tbl).code z (primeOf z) a) (firstCosts z)
    (secondCosts z) (pencilSize (primeOf z)) (costW z) (numLower (nOf (primeOf z)))

/-- The word width of the returned orders. -/
def orderWidth (z : List Bool) : ℕ :=
  scalarProductWordWidth (FoldedTupleShape.pairJoinShape Tbl hG hR hN z) (pencilSize (primeOf z))
    (costW z + 1)

/-- The returned entry for the row `ρ_p` and the column `σ_a`. -/
def entryAt (z : List Bool) (a p : ℕ) : List Bool :=
  blockOf (orderWidth z + 2) ((anchorPacket z a).drop 1) p

/-- The returned order is finite. -/
def FiniteAt (z : List Bool) (a p : ℕ) : Prop := (entryAt z a p)[1]?.getD false = true

/-- The returned finite order. -/
def orderAt (z : List Bool) (a p : ℕ) : ℤ := wordInt ((entryAt z a p).drop 2)

/-- The packed difference `λ(ω_p) - λ(ω_a)` for the `a`th anchor. -/
def targetAt (z : List Bool) (a p : ℕ) : ℤ :=
  posRead (primeOf z) (gaussBound z) p - posRead (primeOf z) (gaussBound z) (ancPos (primeOf z) a)

/-- `ν_min(C_{p,a}) + ω_a ≥ ω_p`, on the packed values. -/
def AtLeast (z : List Bool) (a p : ℕ) : Prop :=
  FiniteAt z a p → ¬ Ellipsoid.negW (orderWidth z + 2) (orderAt z a p - targetAt z a p)

/-- `ν_min(C_{p,a}) + ω_a = ω_p`, on the packed values. -/
def Attained (z : List Bool) (a p : ℕ) : Prop :=
  FiniteAt z a p ∧ ¬ Ellipsoid.negW (orderWidth z + 2) (orderAt z a p - targetAt z a p) ∧
    ¬ Ellipsoid.negW (orderWidth z + 2) (targetAt z a p - orderAt z a p)

/-- The lower position with number `p` is an anchor. -/
def IsAnchorNumber (z : List Bool) (p : ℕ) : Prop :=
  ∃ a < nAl (primeOf z), ancPos (primeOf z) a = p

end

end Counting.AnchorPencil
