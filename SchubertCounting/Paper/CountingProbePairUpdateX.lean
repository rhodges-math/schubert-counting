module

public import SchubertCounting.Paper.CountingProbePairUpdateY

/-! # The update of the first list (Proposition 8.35, case `𝖷`): readback and congruence

After substituting `S_Y` for `𝖸`, the pencil `M` of (8.30) becomes a pencil `𝓜` of size `tq`
over `K(π)` in the `m_F` variables of `𝖷`, and `A_α(S_X, S_Y)` is `𝓜(S_X)` up to the order of
the tensor factors. This module works with any such pencil `𝓜` of size `a`, any tuple `T`
(in Proposition 8.35, `T_X`) with `𝓜(T)` invertible, its probe tuple `S`, and rows `ρ u`,
columns `γ v` (in Proposition 8.35, `(r, u)`, `(c, v)` for `u, v ≤ q`).

* `xArray M ρ γ`: the matrix with entry `((x, u), (y, v))` equal to `M_{(ρ u, x), (γ v, y)}`,
  i.e. `A_α(S_X, S_Y)⁻¹_{r,c}` in the order `[p] × [q]` of (8.28).
* `rowFull`, `colFull`: `R` and `C` of (8.13) with `A(T)⁻¹` replaced by `𝓜(T)⁻¹` and the
  factors tensored with `Id_q`: `R = (Id ⊗ e^T) 𝓜(T)⁻¹ ((e_c ⊗ Id_q) ⊗ Id)`, of size
  `tq × h_X q`, and `C` of size `h_X q × tq`.
* `selCol γ`, `selRow ρ`: `(e_c ⊗ Id_q) ⊗ Id_p` and `(e_r^T ⊗ Id_q) ⊗ Id_p`.
* `x_core`: given integral solutions of the two equations (8.22) at `S` (the witnesses that the
  proof of Proposition 8.35 transfers to `S_Y` by Lemma 8.31), the coefficient system of
  `xStepWith` is consistent and every solution gives the coefficients of
  `π^{2b} A_{α'}`-block below `k`. The readback of `R`, `C` and `C M_i R` from the table is
  Lemma 8.16 entrywise (`Π ⊗ Id_q`).
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve

noncomputable section

variable {K : Type} [Field K] {m n a p q : ℕ}

/-- **`A_α(S_X, S_Y)⁻¹_{r,c}` in the order of (8.28)**: entry `((x, u), (y, v))` of
`xArray M ρ γ` is `M_{(ρ u, x), (γ v, y)}`. -/
def xArray {R : Type*} (M : Matrix (Fin a × Fin p) (Fin a × Fin p) R) (ρ γ : Fin q → Fin a) :
    Matrix (Fin p × Fin q) (Fin p × Fin q) R :=
  Matrix.of fun x y => M (ρ x.2, x.1) (γ y.2, y.1)

/-- **`R ⊗ Id_q`**: the block row of (8.13) for the columns `γ v`, `v ≤ q`. -/
def rowFull (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur K))
    (T : Fin m → Matrix (Fin n) (Fin n) K) (γ : Fin q → Fin a) (e : Fin n) :
    Matrix (Fin a) (Fin n × Fin q) (Laur K) :=
  Matrix.of fun x y => rowBlock A T (Pi.single (γ y.2) 1) e x y.1

/-- **`C ⊗ Id_q`**: the block column of (8.13) for the rows `ρ u`, `u ≤ q`. -/
def colFull (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur K))
    (T : Fin m → Matrix (Fin n) (Fin n) K) (ρ : Fin q → Fin a) (e : Fin n) :
    Matrix (Fin n × Fin q) (Fin a) (Laur K) :=
  Matrix.of fun x y => colBlock A T (Pi.single (ρ x.2) 1) e x.1 y

/-- **`(e_c ⊗ Id_q) ⊗ Id_p`**: the columns `γ v` on every copy. -/
def selCol (γ : Fin q → Fin a) : Matrix (Fin a × Fin p) (Fin q × Fin p) (Laur K) :=
  Matrix.of fun x y => if x.1 = γ y.1 ∧ x.2 = y.2 then 1 else 0

/-- **`(e_r^T ⊗ Id_q) ⊗ Id_p`**: the rows `ρ u` on every copy. -/
def selRow (ρ : Fin q → Fin a) : Matrix (Fin q × Fin p) (Fin a × Fin p) (Laur K) :=
  Matrix.of fun x y => if y.1 = ρ x.1 ∧ x.2 = y.2 then 1 else 0

section Entries

/-- Entries of `(e_r^T ⊗ Id_q ⊗ Id_p) X (e_c ⊗ Id_q ⊗ Id_p)`. -/
theorem selRow_mul_mul_selCol (ρ γ : Fin q → Fin a)
    (X : Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur K)) (x y : Fin q × Fin p) :
    (selRow ρ * X * selCol γ : Matrix (Fin q × Fin p) (Fin q × Fin p) (Laur K)) x y =
      X (ρ x.1, x.2) (γ y.1, y.2) := by
  simp only [Matrix.mul_apply, selRow, selCol, Matrix.of_apply, Fintype.sum_prod_type, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, ite_and]
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq]

/-- Entries of `(C ⊗ Id_p) (e_c ⊗ Id_q ⊗ Id_p)`. -/
theorem copyDiag_mul_selCol (C : Matrix (Fin n × Fin q) (Fin a) (Laur K))
    (γ : Fin q → Fin a) (x : (Fin n × Fin q) × Fin p) (y : Fin q × Fin p) :
    (copyDiag C * selCol γ : Matrix ((Fin n × Fin q) × Fin p) (Fin q × Fin p) (Laur K)) x y =
      if x.2 = y.2 then C x.1 (γ y.1) else 0 := by
  simp only [Matrix.mul_apply, copyDiag, selCol, Matrix.of_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_and]
  by_cases h : x.2 = y.2
  · simp [h, Finset.sum_ite_eq']
  · simp [h, Finset.sum_ite_eq']

/-- Entries of `(e_r^T ⊗ Id_q ⊗ Id_p) (R ⊗ Id_p)`. -/
theorem selRow_mul_copyDiag (ρ : Fin q → Fin a) (R : Matrix (Fin a) (Fin n × Fin q) (Laur K))
    (x : Fin q × Fin p) (y : (Fin n × Fin q) × Fin p) :
    (selRow ρ * copyDiag R : Matrix (Fin q × Fin p) ((Fin n × Fin q) × Fin p) (Laur K)) x y =
      if x.2 = y.2 then R (ρ x.1) y.1 else 0 := by
  simp only [Matrix.mul_apply, copyDiag, selRow, Matrix.of_apply, Fintype.sum_prod_type,
    ite_mul, one_mul, zero_mul, ite_and]
  by_cases h : x.2 = y.2
  · simp [h, Finset.sum_ite_eq]
  · simp [h, Finset.sum_ite_eq]

private theorem mulVec_single_one' {l : Type*} (C : Matrix l (Fin a) (Laur K)) (c : Fin a)
    (j : l) : (C *ᵥ Pi.single c 1) j = C j c := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private theorem single_one_vecMul' {l : Type*} (R : Matrix (Fin a) l (Laur K))
    (c : Fin a) (j : l) : (Pi.single c 1 ᵥ* R) j = R c j := by
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- The readback (8.17) of an integral matrix is integral. -/
theorem isIntMat_probeRead {F : Matrix (Fin ((m + 2) * n)) (Fin ((m + 2) * n)) (Laur K)}
    (hF : IsIntMat F) (e : Fin n) (l : Option (Fin m)) : IsIntMat (probeRead e F l) := by
  intro x y
  cases l with
  | none =>
    refine isIntL_add (hF _ _) (isIntL_sum _ fun z _ => isIntL_mul ?_ (hF _ _))
    beta_reduce
    rw [Matrix.single_apply]
    split_ifs
    · exact isIntL_one
    · exact isIntL_zero
  | some i => exact isIntL_neg (hF _ _)

end Entries

variable {T : Fin m → Matrix (Fin n) (Fin n) K} {e : Fin n}
  {A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur K)}

/-- Block `(u, v)` of size `p` of `xArray (𝓜(S)⁻¹)` is the output for `e_{ρ u}^T`, `e_{γ v}`. -/
theorem tupOut_single_xArray (S : Fin m → Matrix (Fin p) (Fin p) K) (ρ γ : Fin q → Fin a)
    (u v : Fin q) :
    tupOut A S (Pi.single (ρ u) 1) (Pi.single (γ v) 1) =
      Matrix.of fun x y => xArray (Ring.inverse (tensMat A (optLetter S))) ρ γ (x, u) (y, v) :=
  Matrix.ext fun x y => outMat_single_apply _ _ _ x y

/-- **Lemma 8.16 with `Π ⊗ Id_q`**: the products `C 𝓜_l R` with the full `R`, `C` are read
from the first block rows of the blocks `(u, v)` of `xArray (𝓜(S)⁻¹)`. -/
theorem colFull_mul_rowFull (hT : IsUnit (tensMat A (optLetter T))) (ρ γ : Fin q → Fin a)
    (l : Option (Fin m)) (x y : Fin n × Fin q) :
    (colFull A T ρ e * A l * rowFull A T γ e : Matrix (Fin n × Fin q) (Fin n × Fin q) (Laur K))
      x y =
      probeRead e (tupOut A (probeTuple T e) (Pi.single (ρ x.2) 1) (Pi.single (γ y.2) 1)) l
        x.1 y.1 := by
  rw [probeRead_eq hT (Pi.single (ρ x.2) 1) (Pi.single (γ y.2) 1) l]
  simp only [Matrix.mul_apply, colFull, rowFull, Matrix.of_apply]

/-- **The column `C (e_c ⊗ Id_q)`** is read from block `(0, 0)` (Lemma 8.16). -/
theorem colFull_apply_col (hT : IsUnit (tensMat A (optLetter T))) (ρ γ : Fin q → Fin a)
    (x : Fin n × Fin q) (v : Fin q) :
    colFull A T ρ e x (γ v) =
      probeBlk (tupOut A (probeTuple T e) (Pi.single (ρ x.2) 1) (Pi.single (γ v) 1)) 0 0 x.1 e
      := by
  obtain ⟨-, -, -, -, hC, -⟩ := (probe_recovery A T e).2 hT (Pi.single (ρ x.2) 1)
    (Pi.single (γ v) 1)
  rw [← congrFun hC x.1, mulVec_single_one']
  rfl

/-- **The row `(e_r^T ⊗ Id_q) R`** is read from block `(0, 0)` (Lemma 8.16). -/
theorem rowFull_apply_row (hT : IsUnit (tensMat A (optLetter T))) (ρ γ : Fin q → Fin a)
    (u : Fin q) (y : Fin n × Fin q) :
    rowFull A T γ e (ρ u) y =
      probeBlk (tupOut A (probeTuple T e) (Pi.single (ρ u) 1) (Pi.single (γ y.2) 1)) 0 0 e y.1
      := by
  obtain ⟨-, -, -, hR, -, -⟩ := (probe_recovery A T e).2 hT (Pi.single (ρ u) 1)
    (Pi.single (γ y.2) 1)
  rw [← congrFun hR y.1, single_one_vecMul']
  rfl

end

end Counting.ProbePair
