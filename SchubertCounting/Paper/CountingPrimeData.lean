module

public import SchubertCounting.Paper.CountingRecoverHullData
public import SchubertCounting.Paper.CountingLatticeIncidence
public import SchubertCounting.Paper.CountingLatticeDetBound

/-!
# The data at one prime

Fix a prime and `𝕜 = 𝔽_p` (any field `k` here). The square `H` of the square system, after the
substitutions `x_i ↦ π^{a_i} U_i` with the `U_i` free letters, gives data
`A_f = π^{b_f} B_f((π^{a_i} U_i)_i)`, `Σ = diag(π^{g_j})`:
* the letters are the parameters `x_i` (`U_i`), with costs `κ_i` (`Counting.primeData`, field `a`);
* the incidences are the pairs (row block, version) of `H` (`ColSystem.IncIdx`), with `B_f` the
  block `A_f` of the square at `x = U`, `y = 1` (`Counting.primeSqPoly`);
* **a marked inclusion has cost `b_f` equal to the cost of its parameter `y_g`; the other
  incidences have cost zero** (`Counting.primeIncCost`);
* `Σ`: the cost of `t_j` on the anchor row of `j`, and `g_*` on every other row
  (`Counting.primeSigma`);
* `E_0`: the rows of `E` (`Counting.primeObsPoly`), the row of `e` with the external power
  `π^{-cost μ_e}` (`Counting.primeObsExp`).

The rows and columns of `H` and the incidences are numbered by bijections with `Fin s`, `Fin m`,
and the positions by a bijection with `Fin t`.
-/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n)) (L : Label n (numParams a a' z))

/-- The variable coordinates of `H`, which index both its rows and its columns. -/
abbrev PrimeVar : Type := (chartCols a' z).InitIdx ⊕ (chartCols a' z).NewIdx

/-- The candidate incidences of `H`: pairs (row block, version). -/
abbrev PrimeInc : Type := (chartCols a' z).IncIdx

variable (k : Type*) [Field k]

/-- `H` at `x_i = U_i` and `y_g = 1`, over the noncommutative polynomials. -/
noncomputable def primeSqPoly :
    Matrix (PrimeVar a' z) (PrimeVar a' z) (NCPoly k (paramCount a z)) :=
  (chartCols a' z).sq (shearX a z (xLetter a z k)) (fun _ => 1)
    (fun w => (anchorRows z L (allowedEquiv a' z w)).row)
    (fun w => (anchorRows z L (allowedEquiv a' z w)).col)

/-- `E` at `x_i = U_i`, over the noncommutative polynomials. -/
noncomputable def primeObsPoly :
    Matrix (LowerPos n) (PrimeVar a' z) (NCPoly k (paramCount a z)) :=
  (chartCols a' z).obs (shearX a z (xLetter a z k)) LowerPos.row LowerPos.col

/-- **The incidence costs**: the cost of `y_g` on the marked incidence of step `g` (the update
block of `g` with the version of the source column, which carries `y_g`), `0` elsewhere. -/
def primeIncCost (κ : Fin (numParams a a' z) → ℤ) : PrimeInc a' z → ℤ
  | (.inr g, v) => if v = (chartCols a' z).hold g ((chartCols a' z).c g) then
      yCostOf a a' z κ g else 0
  | (.inl _, _) => 0

/-- **The exponents of `Σ`**: the cost of `t_j` on the anchor row of `j`, `g_*` elsewhere. -/
noncomputable def primeSigma (τ : LowerPos n → ℤ) (gs : ℤ) : PrimeVar a' z → ℤ
  | .inl w => τ (anchorRows z L (allowedEquiv a' z w))
  | .inr _ => gs

/-- The external power of the row of `e` in `E_0`: `-cost μ_e`. -/
def primeObsExp (κ : Fin (numParams a a' z) → ℤ) (τ : LowerPos n → ℤ) (e : LowerPos n) : ℤ :=
  -muWt a a' z L κ τ e

variable {a a' z} in
/-- **The data at one prime** for the bijections `eS` (rows and columns of `H`) and
`eF` (incidences), the costs `κ` of the parameters, `τ` of the `t_j` and the high exponent `g_*`. -/
noncomputable def primeData {s m : ℕ} (eS : PrimeVar a' z ≃ Fin s) (eF : PrimeInc a' z ≃ Fin m)
    (κ : Fin (numParams a a' z) → ℤ) (τ : LowerPos n → ℤ) (gs : ℤ) :
    OptData k (paramCount a z) s (Fin m) where
  B f := Matrix.of fun i j =>
    (chartCols a' z).incBlock (primeSqPoly a a' z L k) (eF.symm f) (eS.symm i) (eS.symm j)
  a i := κ ⟨i, by unfold numParams; omega⟩
  b f := primeIncCost a a' z κ (eF.symm f)
  g j := primeSigma a a' z L τ gs (eS.symm j)

variable {a a' z} in
/-- The polynomial rows of `E_0` for the bijections `eO` (positions) and `eS`. -/
noncomputable def primeObs {s t : ℕ} (eS : PrimeVar a' z ≃ Fin s) (eO : LowerPos n ≃ Fin t) :
    Matrix (Fin t) (Fin s) (NCPoly k (paramCount a z)) :=
  Matrix.of fun i j => primeObsPoly a a' z k (eO.symm i) (eS.symm j)

end Counting
