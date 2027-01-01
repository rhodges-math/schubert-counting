module

public import SchubertCounting.Paper.CountingCompletionSeries
public import SchubertCounting.Paper.CountingCompletionCols
public import SchubertCounting.Paper.CountingCompletionScan
public import SchubertCounting.Paper.CountingCompletionMask
public import SchubertCounting.SkewFields.CanonicalComputeSpec

/-!
# The algorithm computing the completion

Input: the full canonical representation `F` of `f`, the full canonical representations `Bᵢ` of the
ordered old basis, the cutoff `δ`, and the alphabet `letters` in order.

1. Form the direct sum of `F` and the `Bᵢ` (`Counting.allData`, `Counting.oldSum`); the stacked
   column at a suffix `s` is `Counting.stackCol s`; the item rows are the start row of a block `Bᵢ`
   (an old basis function) or the row reached by `f` at a prefix `p` (the derivative `∂_p f`)
   (`Counting.itemVec`).
2. Compute the first independent suffix columns in order `≺` by successive length bounds
   (`Counting.testSuffixes`, by `Counting.colRounds`).
3. A row restricted to `D_p` is tested by its values on the test suffixes of primary value below
   `δ - ρ(p)` (`Counting.maskVec`). The retention test (`Counting.retainTest`) is the elimination
   of the masked old basis and earlier retained rows followed by the masked row of `p`.
4. Compute the retained prefixes by rounds `j = 0, …, R` with `R = dim F`
   (`Counting.retainedC`, by `Counting.retainRounds`).
5. For every other prefix `q` used (the empty word and the extensions `p ℓ`), select the first
   independent items and compute the coordinates of the masked row of `q` in them
   (`Counting.selC`, `Counting.coefC`); this gives the rows of the expressions
   (`Counting.exprRowC`) and the representation of the completion (`Counting.complRepC`).
6. Apply the reduction filter and put the result in full canonical form by the full canonical form
  algorithm.

## Cost (field operations in `𝕜`, for the functions as written; for M6)

Let `n = dim F`, `d = ∑ dim Bᵢ`, `D = n + d`, `A = |𝒜|`, `m` the number of old basis functions and
`R ≤ n` the number of retained prefixes. All words handled have length at most `D + 1`.
* `stackCol s`, `itemVec`: `O(D⁴)` (at most `D + 1` products of `D × D` matrices).
* `testSuffixes`: `D + 1` rounds of at most `1 + A D` candidates, each a column and one
  elimination step against at most `D` echelon vectors: `O(A D⁶)`; at most `D` suffixes `T`.
* `maskVec`: `T` columns, `O(D⁵)`. `retainTest`: at most `m + R + 1` masked rows and their
  elimination: `O((m + n) D⁵)`. `retainedC`: `n + 1` rounds of at most `1 + A R` candidates:
  `O(A n² (m + n) D⁵)`, plus `O(A n log (A n))` comparisons of words per round for sorting, each
  decided by comparing the series in canonical form.
* `selC`, `coefC`: `O((m + n) D⁵)` per prefix, for the `1 + A R` prefixes `ε` and `p ℓ`; the rows of
  the expressions add `O((R + d) m)` each.
* Full canonical form: the filtered representation has dimension `N = (1 + A)(R + d)`, and the full
  canonical form algorithm costs `O(A² N⁵)`, that is `O(A⁷ D⁵)`. In all
  `O(A D⁶ + A n² (m + n) D⁵ + A⁷ D⁵)` field operations: polynomial in the sizes of the input
  representations.
-/

@[expose] public section

noncomputable section

namespace Counting

open SkewFields Matrix

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] {k : Type*} [Field k]
  [DecidableEq k] (a : ι → ℤ) [DecidableRel (wordPrec a)] (letters : List (ι × Bool)) (δ : ℤ)
  (F : CanonData (ι × Bool) k) {m : ℕ} (B : Fin m → CanonData (ι × Bool) k)

/-- The representations of `f` and of the old basis, `f` first. -/
def allData : Fin (m + 1) → CanonData (ι × Bool) k := Fin.cons F B

/-- The total dimension of the direct sum. -/
abbrev stackDim : ℕ := ∑ i, (allData F B i).dim

/-- The stacked column `M_s β` of the direct sum at a suffix `s`, in coordinates. -/
def stackCol (s : Word ι) : Fin (stackDim F B) → k := fun j =>
  ((oldSum (allData F B)).mat s *ᵥ (oldSum (allData F B)).term) (finSigmaFinEquiv.symm j)

/-- The row of an item in coordinates: the start row of the old block `i`, or the row reached by
`f` at the prefix `p`. -/
def itemVec : Fin m ⊕ Word ι → Fin (stackDim F B) → k
  | .inl i => fun j => oldStart (allData F B) i.succ (finSigmaFinEquiv.symm j)
  | .inr p => fun j =>
      (oldStart (allData F B) 0 ᵥ* (oldSum (allData F B)).mat p) (finSigmaFinEquiv.symm j)

/-- **The test suffixes**: the first independent suffix columns in order `≺`. -/
def testSuffixes : List (Word ι) :=
  colRounds letters (wordPrec a) (stackCol F B) (stackDim F B)

/-- The values of a row on the test suffixes of primary value below `c`, zero on the others. -/
def maskVec (c : ℤ) (y : Fin (stackDim F B) → k) :
    Fin (testSuffixes a letters F B).length → k :=
  suffixMaskL (wordRho a) (testSuffixes a letters F B) c (suffixRowL (stackCol F B) y)

/-- **The retention test** at `p` against the retained prefixes `acc`: the masked row of `p` is
independent of the masked old basis and the masked rows of `acc`. -/
def retainTest (acc : List (Word ι)) (p : Word ι) : Bool :=
  decide (Sum.inr p ∈ (greedy (fun x => (maskVec a letters F B (δ - wordRho a p) (itemVec F B x),
    ())) [] ((List.finRange m).map Sum.inl ++ acc.map Sum.inr ++ [Sum.inr p])).2)

/-- **The retained prefixes**, in increasing order, by `dim F` rounds. -/
def retainedC : List (Word ι) :=
  retainRounds (wordPrec a) (retainTest a letters δ F B) letters F.dim

/-- The items available at `q`: the old basis, then the prefixes of `ps` earlier than `q`. -/
def itemListC (ps : List (Word ι)) (q : Word ι) : List (Fin m ⊕ Word ι) :=
  (List.finRange m).map Sum.inl ++ (ps.filter fun p => decide (wordPrec a p q)).map Sum.inr

/-- The selected items at `q`: the first independent masked rows. -/
def selC (ps : List (Word ι)) (q : Word ι) : List (Fin m ⊕ Word ι) :=
  (greedy (fun x => (maskVec a letters F B (δ - wordRho a q) (itemVec F B x), ())) []
    (itemListC a ps q)).2

/-- The coefficients of the expression at `q` on the items. -/
def coefC (ps : List (Word ι)) (q : Word ι) (x : Fin m ⊕ Word ι) : k :=
  let sel := selC a letters δ F B ps q
  let c := coords (fun t : Fin sel.length =>
      maskVec a letters F B (δ - wordRho a q) (itemVec F B (sel.get t)))
    (maskVec a letters F B (δ - wordRho a q) (itemVec F B (Sum.inr q)))
  ∑ t, if sel.get t = x then c t else 0

/-- The row of the expression at `q` in the states (new states `ps`, then the old blocks). -/
def exprRowC (ps : List (Word ι)) (q : Word ι) : Fin ps.length ⊕ (Σ i, Fin (B i).dim) → k :=
  if h : q ∈ ps then Pi.single (Sum.inl ⟨ps.idxOf q, List.idxOf_lt_length_of_mem h⟩) 1
  else Sum.elim (fun j => coefC a letters δ F B ps q (Sum.inr (ps.get j)))
    fun x => ∑ i, coefC a letters δ F B ps q (Sum.inl i) * oldStart B i x

/-- The representation of the completion computed from the retained list `ps`. -/
def complRepC (ps : List (Word ι)) : LinRep k (ι × Bool) (Fin ps.length ⊕ Σ i, Fin (B i).dim) where
  start := exprRowC a letters δ F B ps []
  trans ℓ := Matrix.of fun x => Sum.elim (fun j => exprRowC a letters δ F B ps (ps.get j ++ [ℓ]))
    (fun x' => Sum.elim 0 ((oldSum B).trans ℓ x')) x
  term := Sum.elim (fun j => if wordRho a (ps.get j) < δ then F.rep.eval (ps.get j) else 0)
    (oldSum B).term

end Counting
