module

public import SchubertCounting.Paper.CountingLatticeSeries
public import SchubertCounting.SkewFields.Closure
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Lean.Meta.Tactic.Simp.Rewrite
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# The lattice optimization problem

`𝕜` is a field (finite for the lattice optimizer), `r` the number of letters `U_i`, and for a
field `K ⊇ 𝕜` the division ring `𝔻_K` is `Counting.SkewD K r`, the rational closure of `K` and the
letters in the Malcev–Neumann series of the free group for the Magnus order. The constants of `K`
are central in `𝔻_K((π))` (`constL`), and the letter `U_i` at cost `a_i` is `π^{a_i} U_i`
(`letterL`).

* `NCPoly 𝕜 r`: noncommutative polynomials in the letters over `𝕜` (the entries of the `B_f`,
  which may be given by acyclic graphs: the sum over paths of the products of the edge labels);
  `ncEval c X p` evaluates them in any ring.
* `OptData`: the data `B_f`, `a_i`, `b_f`, `g_j`.
* `rawMat`: **the costed matrices** `A_f = π^{b_f} B_f((π^{a_i} U_i)_i)` over `𝔻_K((π))`;
  `sigmaMat`: `Σ = diag(π^{g_1}, …, π^{g_s})`.
* `IsFeasible`, `IsMaximizing`, `IsMaxValue`, `IsLeastMaxPair`: **the problem** of maximizing
  `vol R - vol V` over lattices with `A_f V ⊆ R` for all `f`, and its least maximizing pair with
  `Σ𝒪^s ⊆ R`.
* `secondPencil`: **the pencil** `H(Y) = ∑_f A_f ⊗ Y_f`; it is *full* if it is invertible.
* `HasNormalBasis`: a lattice with a basis `φ_a(L) D_0`, `L` lower unitriangular over `𝔻`,
  given by rational expressions (`φ_a` evaluates the same expressions at the letters
  `π^{a_i} U_i`), and `D_0 = diag(π^{d_i})`.
* `anchorGen`: **the columns** `(H⁻¹A_{f_r}) ⋯ (H⁻¹A_{f_1}) H⁻¹ Σ e_j`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Letters

variable (K : Type*) [Field K] (r : ℕ)

/-- **`𝔻_K`**: the free skew field on the letters `U_0, …, U_{r-1}` over `K`, realized as the
rational closure in the Malcev–Neumann series for the Magnus order. -/
abbrev SkewD : Type _ := FreeSkewField K (Fin r)

/-- The letter `U_i` in `𝔻_K`. -/
noncomputable def letterD (i : Fin r) : SkewD K r :=
  ⟨SeriesField.U 0 i, Subfield.subset_closure (Or.inr ⟨i, rfl⟩)⟩

/-- The constants `K → 𝔻_K`. -/
noncomputable def constD : K →+* SkewD K r :=
  (algebraMap K (SeriesField K (Fin r) 0)).codRestrict (rationalClosure K (Fin r) 0)
    fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩)

/-- The constants `K → 𝔻_K((π))`; they commute with the letters and with `π`. -/
noncomputable def constL : K →+* Laur (SkewD K r) := MNSeries.C.comp (constD K r)

/-- The letter at cost `a_i`: `π^{a_i} U_i` in `𝔻_K((π))`. -/
noncomputable def letterL (a : Fin r → ℤ) (i : Fin r) : Laur (SkewD K r) :=
  piPow (a i) * MNSeries.C (letterD K r i)

end Letters

/-- Noncommutative polynomials in the letters `U_0, …, U_{r-1}` over `𝕜`. -/
abbrev NCPoly (k : Type*) [Field k] (r : ℕ) : Type _ := MonoidAlgebra k (FreeMonoid (Fin r))

/-- Evaluation of a noncommutative polynomial in a ring `R`, with constants through `c` and the
letters at `X`: each word is sent to the ordered product of its letters. -/
noncomputable def ncEval {k R : Type*} [Field k] [Ring R] {r : ℕ} (c : k →+* R) (X : Fin r → R)
    (p : NCPoly k r) : R :=
  p.coeff.sum fun w x => c x * (w.toList.map X).prod

/-- **The data of the lattice optimization problem**: the polynomial matrices `B_f` (one for each
incidence `f ∈ F`) and the integer costs `a_i` of the letters, `b_f` of the incidences and `g_j`
of the initial vectors. -/
structure OptData (k : Type*) [Field k] (r s : ℕ) (F : Type*) where
  /-- The polynomial matrices `B_f`. -/
  B : F → Matrix (Fin s) (Fin s) (NCPoly k r)
  /-- The costs `a_i` of the letters. -/
  a : Fin r → ℤ
  /-- The costs `b_f` of the incidences. -/
  b : F → ℤ
  /-- The exponents `g_j` of `Σ`. -/
  g : Fin s → ℤ

namespace OptData

variable {k : Type*} [Field k] {r s : ℕ} {F : Type*} [Fintype F] (P : OptData k r s F)

/-- **The costed matrices** `A_f = π^{b_f} B_f((π^{a_i} U_i)_i)` over `𝔻_K((π))`, for a field
`K ⊇ 𝕜`. -/
noncomputable def rawMat (K : Type*) [Field K] [Algebra k K] (f : F) :
    Matrix (Fin s) (Fin s) (Laur (SkewD K r)) := fun i j =>
  piPow (P.b f) * ncEval ((constL K r).comp (algebraMap k K)) (letterL K r P.a) (P.B f i j)

/-- `H = ∑_f A_f` over `𝔻((π))`. -/
noncomputable def pencilSum : Matrix (Fin s) (Fin s) (Laur (SkewD k r)) :=
  ∑ f, P.rawMat k f

/-- `Σ = diag(π^{g_1}, …, π^{g_s})`; its columns are the initial vectors. -/
noncomputable def sigmaMat : Matrix (Fin s) (Fin s) (Laur (SkewD k r)) :=
  diagonal fun i => piPow (P.g i)

/-- **The pencil** `H(Y) = ∑_f A_f ⊗ Y_f` over `𝔻_K((π))`, for `Y_f ∈ Mat_h(K)` (the entries of
`Y_f` commute with the letters). -/
noncomputable def secondPencil (K : Type*) [Field K] [Algebra k K] {h : ℕ}
    (Y : F → Matrix (Fin h) (Fin h) K) :
    Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r)) := fun p q =>
  ∑ f, P.rawMat K f p.1 q.1 * constL K r (Y f p.2 q.2)

/-- A **full substitution** exists: `H(Y)` is invertible for some `h ≥ 1`, some finite extension
`K` of `𝕜` and some `Y_f ∈ Mat_h(K)`. -/
def HasFull : Prop :=
  ∃ (h : ℕ) (K : Type) (_ : Field K) (_ : Algebra k K) (_ : FiniteDimensional k K)
    (Y : F → Matrix (Fin h) (Fin h) K), 0 < h ∧ IsUnit (P.secondPencil K Y)

/-- A pair of lattices is **feasible**: `A_f V ⊆ R` for every `f`. -/
def IsFeasible (V R : Set (Fin s → Laur (SkewD k r))) : Prop :=
  IsLattice V ∧ IsLattice R ∧ ∀ f, ∀ x ∈ V, P.rawMat k f *ᵥ x ∈ R

/-- A feasible pair with `vol R - vol V = d`. -/
def IsMaximizing (d : ℤ) (V R : Set (Fin s → Laur (SkewD k r))) : Prop :=
  P.IsFeasible V R ∧ ∃ vV vR : ℤ, HasVol V vV ∧ HasVol R vR ∧ vR - vV = d

/-- **The maximum**: `d` is the maximum of `vol R - vol V` over feasible pairs. -/
def IsMaxValue (d : ℤ) : Prop :=
  (∀ V R : Set (Fin s → Laur (SkewD k r)), ∀ vV vR : ℤ, P.IsFeasible V R → HasVol V vV →
    HasVol R vR → vR - vV ≤ d) ∧ ∃ V R, P.IsMaximizing d V R

/-- The **least maximizing pair** with `Σ𝒪^s ⊆ R`, both lattices ordered by inclusion. -/
def IsLeastMaxPair (d : ℤ) (Vs Rs : Set (Fin s → Laur (SkewD k r))) : Prop :=
  P.IsMaximizing d Vs Rs ∧ latOf P.sigmaMat ⊆ Rs ∧
    ∀ V R, P.IsMaximizing d V R → latOf P.sigmaMat ⊆ R → Vs ⊆ V ∧ Rs ⊆ R

/-- The columns for `H⁻¹ = Hi`: for the word `w = f_1 ⋯ f_r` and the index `j`,
`(H⁻¹A_{f_r}) ⋯ (H⁻¹A_{f_1}) H⁻¹ Σ e_j`. -/
noncomputable def anchorGen (Hi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))) (w : List F)
    (j : Fin s) : Fin s → Laur (SkewD k r) :=
  w.foldl (fun v f => Hi *ᵥ (P.rawMat k f *ᵥ v)) fun i => (Hi * P.sigmaMat) i j

end OptData

variable {k : Type*} [Field k] {r s : ℕ}

/-- A matrix of rational expressions that is lower unitriangular as written: the constant `0`
above the diagonal and the constant `1` on it. -/
def IsUniLowerExpr (Lx : Matrix (Fin s) (Fin s) (RatExpr k (Fin r))) : Prop :=
  ∀ i j, (i < j → Lx i j = .const 0) ∧ (i = j → Lx i j = .const 1)

/-- A lattice with a basis matrix **`φ_a(L) D_0`**: `L` lower unitriangular over `𝔻`, given by
rational expressions defined over `𝔻`; `φ_a(L)` is the value of the same expressions at the
letters `π^{a_i} U_i`; `D_0 = diag(π^{d_i})`. -/
def HasNormalBasis (a : Fin r → ℤ) (W : Set (Fin s → Laur (SkewD k r))) : Prop :=
  ∃ (Lx : Matrix (Fin s) (Fin s) (RatExpr k (Fin r))) (L : Matrix (Fin s) (Fin s) (SkewD k r))
    (Lφ : Matrix (Fin s) (Fin s) (Laur (SkewD k r))) (dd : Fin s → ℤ),
    IsUniLowerExpr Lx ∧ (∀ i j, (Lx i j).Eval (constD k r) (letterD k r) (L i j)) ∧
    (∀ i j, (Lx i j).Eval (constL k r) (letterL k r a) (Lφ i j)) ∧
    latOf (Lφ * diagonal fun i => piPow (dd i)) = W

end Counting
