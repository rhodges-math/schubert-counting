module

public import SchubertCounting.Paper.CountingLatticeOptimizer
public import SchubertCounting.LinearProgramming.Vectors.Blocks
public import Complexitylib.Classes.P
public import Mathlib.Algebra.Field.ZMod

/-!
# The lattice optimizer in polynomial time (statement)

The input of the lattice optimizer over the prime fields `𝔽_p`, as a bit string (`optimizerEnc`).

* An **acyclic description** (`AcycDesc p r`) has vertices `0, …, V - 1` and edges `(i, j, λ)`
  with `i < j < V`, each labelled by a constant of `𝔽_p` or a letter `U_i`. Its value
  (`AcycDesc.val`) is the sum, over the paths from `0` to `V - 1`, of the products of the labels
  in path order.
* **Encodings.** The prime, the numbers of vertices, the constants (as natural numbers below
  `p`), the letter indices and the sizes are written in unary; a list is the concatenation of its
  self-delimited entries (`listEnc`); the costs are words of a common width `W` (`vecStr`); an
  integer `d` is `pair` of the binary digits of `max(d, 0)` and of `max(-d, 0)` (`intEnc`).
* **The optimizer** (`OptSpec`, in `CountingPrimeTestSound`): on the prime `p` in unary,
  descriptions of the entries of the `B_f` and the costs `a_i`, `b_f` (with `Σ = I`), it returns
  `[false]` when no full substitution exists, and otherwise `true` followed by the maximum `d` of
  `vol R - vol V` over feasible pairs, which satisfies the min formula. Its running time is
  polynomial in the input length; this includes `p` (the bit cost is polynomial in the
  characteristic `p₀`), the sizes of the descriptions and the bit lengths of the costs.
-/

@[expose] public section

namespace Counting

open Complexity LinearProgramming

/-- An **acyclic description** over `𝔽_p` in `r` letters: `V` vertices and labelled edges
`(i, j, λ)`; an edge is used when `i < j < V`, and its label is a constant `λ = inl c` (read
modulo `p`) or a letter `λ = inr i`. -/
structure AcycDesc (p r : ℕ) where
  /-- The number of vertices. -/
  V : ℕ
  /-- The labelled edges. -/
  edges : List (ℕ × ℕ × (ℕ ⊕ Fin r))

namespace AcycDesc

variable {p r : ℕ} [Fact p.Prime]

/-- The value of a label: the constant `c` of `𝔽_p` or the letter `U_i`. -/
noncomputable def labVal : ℕ ⊕ Fin r → NCPoly (ZMod p) r
  | .inl c => MonoidAlgebra.single 1 (c : ZMod p)
  | .inr i => MonoidAlgebra.single (FreeMonoid.of i) 1

/-- The sum over the paths from `i` to `V - 1` with at most `k` edges of the products of their
labels in path order. -/
noncomputable def walk (D : AcycDesc p r) : ℕ → ℕ → NCPoly (ZMod p) r
  | 0, i => if i + 1 = D.V then 1 else 0
  | k + 1, i => (if i + 1 = D.V then 1 else 0) +
      (D.edges.map fun e =>
        if e.1 = i ∧ i < e.2.1 ∧ e.2.1 < D.V then labVal e.2.2 * D.walk k e.2.1 else 0).sum

/-- **The value** of an acyclic description: the sum over all paths from `0` to `V - 1` (every
path has fewer than `V` edges) of the products of the labels in path order. -/
noncomputable def val (D : AcycDesc p r) : NCPoly (ZMod p) r := D.walk D.V 0

end AcycDesc

/-- A list of strings as the concatenation of its self-delimited entries. -/
def listEnc (l : List (List Bool)) : List Bool := (l.map delimit).flatten

/-- An integer `d` as `pair` of the binary digits of `max(d, 0)` and of `max(-d, 0)`. -/
def intEnc (d : ℤ) : List Bool := pair d.toNat.bits (-d).toNat.bits

/-- A vector indexed by `Fin r`, extended by zero to all natural indices. -/
def extZ {r : ℕ} (a : Fin r → ℤ) (i : ℕ) : ℤ := if h : i < r then a ⟨i, h⟩ else 0

namespace AcycDesc

variable {p r : ℕ}

/-- The code of a label: `pair [false] c` for a constant `c`, `pair [true] i` for the letter
`U_i`, in unary. -/
def labEnc : ℕ ⊕ Fin r → List Bool
  | .inl c => pair [false] (List.replicate c true)
  | .inr i => pair [true] (List.replicate i true)

/-- The code of an acyclic description: the number of vertices in unary, then the list of the
edges `pair i (pair j λ)`. -/
def enc (D : AcycDesc p r) : List Bool :=
  pair (List.replicate D.V true)
    (listEnc (D.edges.map fun e =>
      pair (List.replicate e.1 true) (pair (List.replicate e.2.1 true) (labEnc e.2.2))))

end AcycDesc

/-- The code of a family of `s × s` matrices of acyclic descriptions: `r` and `s` in unary, then
the list over `f` of the lists of rows, each row the list of the codes of its entries. -/
def encB {p r m s : ℕ} (B : Fin m → Fin s → Fin s → AcycDesc p r) : List Bool :=
  pair (List.replicate r true) (pair (List.replicate s true)
    (listEnc (List.ofFn fun f => listEnc (List.ofFn fun i =>
      listEnc (List.ofFn fun j => (B f i j).enc)))))

/-- The data `OptData` over `𝔽_p` given by descriptions: `B_f` has the values of the
descriptions as entries, with costs `a`, `b` and the exponents `g` of `Σ`. -/
noncomputable def descData {p r m s : ℕ} [Fact p.Prime] (B : Fin m → Fin s → Fin s → AcycDesc p r)
    (a : Fin r → ℤ) (b : Fin m → ℤ) (g : Fin s → ℤ) : OptData (ZMod p) r s (Fin m) :=
  ⟨fun f => Matrix.of fun i j => (B f i j).val, a, b, g⟩

/-- The input of the optimizer: the prime in unary, the descriptions, and the costs `a`, `b` as
words of width `W`. -/
def optimizerEnc {p r m s : ℕ} (W : ℕ) (B : Fin m → Fin s → Fin s → AcycDesc p r) (a : Fin r → ℤ)
    (b : Fin m → ℤ) : List Bool :=
  pair (List.replicate p true) (pair (encB B) (pair (vecStr W (extZ a) r) (vecStr W (extZ b) m)))

end Counting
