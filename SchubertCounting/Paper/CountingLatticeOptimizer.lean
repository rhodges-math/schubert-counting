module

public import SchubertCounting.Paper.CountingLatticeProblem

/-!
# The lattice optimizer (statement)

This file states the mathematical content of the lattice optimization algorithm as a `Prop`,
`Counting.LatticeOptimizer`, which is used as a hypothesis. For data `P` (`OptData`) over a finite
field `𝕜` for which a full substitution exists (`OptData.HasFull`), the maximum `d` of the lattice
optimization problem exists and (`OptData.IsOptimum`):
* `d` is the maximum of `vol R - vol V` over feasible pairs (`IsMaxValue`);
* **the min formula**: `d = min h⁻¹ orddet H(Y)` over all full substitutions (`MinFormula`);
* there is a least maximizing pair `(V_*, R_*)` with `Σ𝒪^s ⊆ R_*`, and both lattices have bases
  of the form `φ_a(L) D_0`, `L` lower unitriangular over `𝔻` (`HasNormalBasis`);
* if `H = ∑_f A_f` attains the minimum at size one, then `R_* = H V_*` and `V_*` is the right
  `𝒪`-span of the columns `(H⁻¹A_{f_r}) ⋯ (H⁻¹A_{f_1}) H⁻¹ Σ e_j` (`SizeOne`).

The algorithmic assertions (a deterministic algorithm deciding whether a full substitution exists
and computing `d`, a linear system for `L` and the exponents `d_i`, with bit cost polynomial in the
sizes of the matrices and their acyclic descriptions, the bit lengths of the costs,
`[𝕜 : 𝔽_{p₀}]` and `p₀`) concern encodings of these data and are stated with the polynomial-time
layer.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

namespace OptData

variable {k : Type} [Field k] {r s : ℕ} {F : Type} [Fintype F] (P : OptData k r s F)

/-- **The min formula**: `d = min h⁻¹ orddet H(Y)` over all full substitutions (`h ≥ 1`, `K` a
finite extension of `𝕜`, `Y_f ∈ Mat_h(K)`), and the minimum is attained. -/
def MinFormula (d : ℤ) : Prop :=
  (∀ (h : ℕ) (K : Type) [Field K] [Algebra k K] [FiniteDimensional k K]
    (Y : F → Matrix (Fin h) (Fin h) K) (e : ℤ), 0 < h → IsOrdDet (P.secondPencil K Y) e →
      (h : ℤ) * d ≤ e) ∧
  ∃ (h : ℕ) (K : Type) (_ : Field K) (_ : Algebra k K) (_ : FiniteDimensional k K)
    (Y : F → Matrix (Fin h) (Fin h) K), 0 < h ∧ IsOrdDet (P.secondPencil K Y) (h * d)

/-- The size-one clause: if `H = ∑_f A_f` attains the minimum `d` at size one, then `R_* = H V_*`
and `V_*` is the right `𝒪`-span of the columns `(H⁻¹A_{f_r}) ⋯ (H⁻¹A_{f_1}) H⁻¹ Σ e_j` for
`0 ≤ r < s` and all `j`. -/
def SizeOne (d : ℤ) (Vs Rs : Set (Fin s → Laur (SkewD k r))) : Prop :=
  IsOrdDet P.pencilSum d → ∀ Hi : Matrix (Fin s) (Fin s) (Laur (SkewD k r)),
    P.pencilSum * Hi = 1 → Hi * P.pencilSum = 1 →
      Rs = (fun x => P.pencilSum *ᵥ x) '' Vs ∧
      Vs = rSpan {x | ∃ (w : List F) (j : Fin s), w.length < s ∧ x = P.anchorGen Hi w j}

/-- **The conclusion of the lattice optimizer** for the data `P`: `d` is the maximum of
`vol R - vol V` over feasible pairs, it obeys the min formula, `(Vs, Rs)` is the least maximizing
pair with `Σ𝒪^s ⊆ Rs`, both have bases `φ_a(L) D_0`, and the size-one clause holds. -/
def IsOptimum (d : ℤ) (Vs Rs : Set (Fin s → Laur (SkewD k r))) : Prop :=
  P.IsMaxValue d ∧ P.MinFormula d ∧ P.IsLeastMaxPair d Vs Rs ∧
    HasNormalBasis P.a Vs ∧ HasNormalBasis P.a Rs ∧ P.SizeOne d Vs Rs

end OptData

/-- **The lattice optimizer** (mathematical content): for a finite field `𝕜` and data `OptData`
for which a full substitution exists, the maximum of `vol R - vol V` over feasible pairs and its
least pair exist with the properties of `OptData.IsOptimum`. -/
def LatticeOptimizer : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (r s : ℕ) (F : Type) [Fintype F] (P : OptData k r s F),
    P.HasFull → ∃ (d : ℤ) (Vs Rs : Set (Fin s → Laur (SkewD k r))), P.IsOptimum d Vs Rs

end Counting
