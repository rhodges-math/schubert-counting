module

public import SchubertCounting.Paper.CountingProbePairUpdateXSel
public import SchubertCounting.Paper.CountingProbePairSolvesAlg
public import SchubertCounting.Paper.CountingBitStep3Factors

/-! # The first witness after substituting `S_Y` (proof of Proposition 8.35, (8.38))

Lemma 8.21 applied over `E` to `π^d M` (the pencil (8.30) of size `t` at `T_X`, `S = S_X`) gives
an integral `x_0` over `E(π)` with `(R ⊗ Id_p) x_0 = π^b M_ε(S_X)⁻¹ (e_c ⊗ Id_p)` (8.22). For
each `i, j ≤ p`, column `j` of row block `i` is `R (Id_{h_X} ⊗ e_i^T) x_0 e_j = z` with `R`, `z`
as in (8.38); with `N = N₁ ⊕ N₂` for the pencils `N₁ = π^d A_α(T_X, ·)` and
`N₂ = π^{d+ε_0} A_{α'}(S_X, ·)` (so `N(𝖸) = π^d M(T_X) ⊕ π^d M_ε(S_X)`) and the matrices
`P = (Id_t ⊗ e_1^T, π^b (Id_t ⊗ e_i^T))`, `Q = (e_c ⊗ Id_{h_X}; 0)`, `η_c = (0; e_c ⊗ e_j)`,
Lemma 8.31 (i) gives an integral solution after substituting `S_Y` (`two_solves_dsum_column`).
Placing the `p²` solutions at the positions of the entries `(i, j)` gives an integral solution of
the first equation of (8.22) for the pencil `π^d A_α(·, S_Y)` at `T_X` (`x_witness_col`).
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve CentralMultivar

noncomputable section

section Entries

variable {D : Type*} [DivisionRing D] {a n p q : ℕ}

/-- The entries of `R = (Id ⊗ e^T) A(T)⁻¹ (e_c ⊗ Id)`. -/
theorem rightSlice_single (W : Matrix (Fin a × Fin n) (Fin a × Fin n) D) (c : Fin a) (e : Fin n)
    (x : Fin a) (k : Fin n) :
    rightSlice e (W * repeatCol (Pi.single c (1 : D)) : Matrix (Fin a × Fin n) (Fin n) D) x k =
      W (x, e) (c, k) := by
  simp [rightSlice, repeatCol, Matrix.mul_apply, Fintype.sum_prod_type, Pi.single_apply,
    mul_ite, Finset.sum_ite_eq']

/-- The entries of `C = (e_r^T ⊗ Id) A(T)⁻¹ (Id ⊗ e)`. -/
theorem leftSlice_single (W : Matrix (Fin a × Fin n) (Fin a × Fin n) D) (r : Fin a) (e : Fin n)
    (k : Fin n) (y : Fin a) :
    leftSlice e (repeatRow (Pi.single r (1 : D)) * W : Matrix (Fin n) (Fin a × Fin n) D) k y =
      W (r, k) (y, e) := by
  simp [leftSlice, repeatRow, Matrix.mul_apply, Fintype.sum_prod_type, Pi.single_apply,
    ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq]

/-- The columns `(c, j)`. -/
theorem mul_repeatCol_single {ι : Type*} (W : Matrix ι (Fin a × Fin n) D) (c : Fin a) (x : ι)
    (j : Fin n) : (W * repeatCol (Pi.single c (1 : D)) : Matrix ι (Fin n) D) x j = W x (c, j) := by
  simp [repeatCol, Matrix.mul_apply, Fintype.sum_prod_type, Pi.single_apply, mul_ite,
    Finset.sum_ite_eq']

/-- The rows `(r, i)`. -/
theorem repeatRow_single_mul {ι : Type*} (W : Matrix (Fin a × Fin n) ι D) (r : Fin a) (i : Fin n)
    (y : ι) : (repeatRow (Pi.single r (1 : D)) * W : Matrix (Fin n) ι D) i y = W (r, i) y := by
  simp [repeatRow, Matrix.mul_apply, Fintype.sum_prod_type, Pi.single_apply, ite_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq]

/-- A copy of `R` on each coordinate of `Fin p`, times `x`. -/
theorem copyDiag_mul_apply {ι κ ν : Type*} [Fintype κ] (R : Matrix ι κ D)
    (X : Matrix (κ × Fin p) ν D) (x : ι) (i : Fin p) (v : ν) :
    (copyDiag R * X : Matrix (ι × Fin p) ν D) (x, i) v = ∑ k, R x k * X (k, i) v := by
  simp [copyDiag, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_eq]

/-- `y` times a copy of `C` on each coordinate of `Fin p`. -/
theorem mul_copyDiag_apply {ι κ ν : Type*} [Fintype κ] (Cm : Matrix κ ι D)
    (Y : Matrix ν (κ × Fin p) D) (u : ν) (x : ι) (j : Fin p) :
    (Y * copyDiag Cm : Matrix ν (ι × Fin p) D) u (x, j) = ∑ k, Y u (k, j) * Cm k x := by
  simp [copyDiag, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, Finset.sum_ite_eq']

end Entries

variable {K : Type} [Field K] {mF mG h nX nY t s sY : ℕ}

/-- The columns `(γ v, j)`. -/
theorem mul_selCol_apply {a p q : ℕ} (W : Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur K))
    (γ : Fin q → Fin a) (x : Fin a × Fin p) (v : Fin q) (j : Fin p) :
    (W * selCol γ : Matrix (Fin a × Fin p) (Fin q × Fin p) (Laur K)) x (v, j) = W x (γ v, j) := by
  simp [selCol, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, Finset.sum_ite_eq', ite_and]

/-- The rows `(ρ u, i)`. -/
theorem selRow_mul_apply {a p q : ℕ} (W : Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur K))
    (ρ : Fin q → Fin a) (u : Fin q) (i : Fin p) (y : Fin a × Fin p) :
    (selRow ρ * W : Matrix (Fin q × Fin p) (Fin a × Fin p) (Laur K)) (u, i) y = W (ρ u, i) y := by
  simp [selRow, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_eq', ite_and,
    Finset.sum_ite_eq]


/-- The evaluation of `π^d A_α(·, S_Y)` at `T` is that of `π^d A_α(T, ·)` at `S_Y`, regrouped. -/
theorem tensMat_fixedY_piScale (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) {q n : ℕ} (SY : Fin mG → Matrix (Fin q) (Fin q) K)
    (T : Fin mF → Matrix (Fin n) (Fin n) K) (d : ℤ) :
    tensMat (fun l => piScale d (fixedYPencil C α SY l)) (optLetter T) =
      (tensMat (fun l => piScale d (fixedXPencil C α T l)) (optLetter SY)).submatrix
        (swapIndex t q n) (swapIndex t q n) := by
  rw [tensMat_piScale_E, tensMat_piScale_E, tensMat_fixedY]
  rfl

local notation "PX" => (mF + 2) * nX
local notation "QY" => (mG + 2) * nY

/-- **The first witness of (8.22) at `S_Y`** (proof of Proposition 8.35, (8.38)). Let `T_X`
satisfy the conclusions of Proposition 7.48 and Lemma 8.3 over `E` (size `1 ≤ t ≤ s`), let
`T_Y` satisfy that of Proposition 7.48 over `K` with `(h_X + p + 1) t ≤ s_Y`, let `π^d M(𝖷)` be
invertible and `b ≥ t`. Then for `B = π^d A_α(·, S_Y)` and the columns `γ v = (c, v)`, the
equation `(R ⊗ Id_p) x = π^b B_ε(S_X)⁻¹ (e_c ⊗ Id_{qp})` of (8.22), with `R` formed from
`B(T_X)`, has an integral solution. -/
theorem x_witness_col (R : YAlgebra K mF mG h)
    {TX : Fin mF → Matrix (Fin nX) (Fin nX) K} (eX : Fin nX)
    {TY : Fin mG → Matrix (Fin nY) (Fin nY) K} (eY : Fin nY)
    (hPX : OutputPreservation R.E TX s h) (hBitX : BitBound R.E mF h t) (ht : 1 ≤ t)
    (hts : t ≤ s) (hPY : OutputPreservation K TY sY h) (hdt : t * nX + t * PX + t ≤ sY)
    (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K) (α α' : Fin mF ⊕ Fin mG → ℤ)
    (ε : Option (Fin mF) → Bool) (hYa : ∀ j, α' (.inr j) = α (.inr j))
    (hXa : ∀ i, α' (.inl i) + (ε none).toNat = α (.inl i) + (ε (some i)).toNat) (d : ℤ)
    (hGM : IsUnit (genEval (fun l => piScale d (firstListPencil C α R.Y l)) h)) (c : Fin t)
    (b : ℕ) (hb : t ≤ b) :
    ∃ x : Matrix ((Fin nX × Fin QY) × Fin PX) (Fin QY × Fin PX) (Laur K), IsIntMat x ∧
      copyDiag (rowFull (fun l => piScale d (fixedYPencil C α (probeTuple TY eY) l)) TX
        (fun v => finProdFinEquiv (c, v)) eX) * x =
      piScale (b : ℤ) (Ring.inverse (tensMat (bitPencil ε
        (fun l => piScale d (fixedYPencil C α (probeTuple TY eY) l)))
          (optLetter (probeTuple TX eX))) * selCol (fun v => finProdFinEquiv (c, v))) := by
  set SX := probeTuple TX eX
  set SY := probeTuple TY eY
  set M : Option (Fin mF) → Matrix (Fin t) (Fin t) (Laur R.E) :=
    fun l => piScale d (firstListPencil C α R.Y l)
  set N₁ := fun l => piScale d (fixedXPencil C α TX l)
  set N₂ := fun l => piScale (d + (ε none).toNat) (fixedXPencil C α' SX l)
  obtain ⟨hMε, ⟨x0, hx0I, hx0⟩, -⟩ := probe_factors (e := eX) hPX hBitX ht hts hGM ε
    (Pi.single c 1) (Pi.single c 1) b hb
  have hbM : bitPencil ε M = fun l => piScale (d + (ε none).toNat) (firstListPencil C α' R.Y l) :=
    bitPencil_firstList C α α' R.Y d ε hYa hXa
  have hE₁ : evalLetters R.Y N₁ = (tensMat M (optLetter TX)).submatrix finProdFinEquiv.symm
      finProdFinEquiv.symm := evalLetters_fixedX_piScale C α R.Y TX d
  have hE₂ : evalLetters R.Y N₂ = (tensMat (bitPencil ε M) (optLetter SX)).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm := by
    rw [hbM]
    exact evalLetters_fixedX_piScale C α' R.Y SX _
  have hTX := (probe_orders (e := eX) hPX ht hts hGM).1
  have hN₁ : IsUnit (evalLetters R.Y N₁) := by
    rw [hE₁, isUnit_submatrix_iff]
    exact hTX
  have hN₂ : IsUnit (evalLetters R.Y N₂) := by
    rw [hE₂, isUnit_submatrix_iff]
    exact hMε
  have key : ∀ i j : Fin PX, ∃ xij : Matrix (Fin nX × Fin QY) (Fin QY) (Laur K), IsIntMat xij ∧
      rankKronR (rowSel (fun t₁ => finProdFinEquiv (t₁, eX)) (1 : Laur K)) *
        Ring.inverse (tensMat N₁ (optLetter SY)) *
        rankKronR (colSel (fun k => finProdFinEquiv (c, k))) * xij =
      rankKronR (rowSel (fun t₁ => finProdFinEquiv (t₁, i)) (piPow (b : ℤ) : Laur K)) *
        Ring.inverse (tensMat N₂ (optLetter SY)) *
        repeatCol (Pi.single (finProdFinEquiv (c, j)) (1 : Laur K)) := by
    intro i j
    refine (two_solves_dsum_column hPY eY R.letterSplit N₁ N₂ hN₁ hN₂ hdt _ _ _ _
      ⟨fun k => x0 (k, i) j, fun k => hx0I _ _, ?_⟩).2.2
    rw [rowSel_map, rowSel_map, colSel_map, single_map, map_one, rowSel_mul_mulVec_single]
    funext t₁
    have h0 := congrFun (congrFun hx0 (t₁, i)) j
    rw [copyDiag_mul_apply] at h0
    simp only [piScale, Matrix.of_apply, mul_repeatCol_single] at h0
    simp only [Matrix.mulVec, dotProduct, rowSel_mul_mul_colSel, one_mul]
    change ∑ k, Ring.inverse (evalLetters R.Y N₁) _ _ * _ =
      _ * Ring.inverse (evalLetters R.Y N₂) _ _
    rw [hE₁, hE₂, inverse_submatrix_equiv, inverse_submatrix_equiv]
    simp only [submatrix_apply, Equiv.symm_apply_apply, mapL_piPow]
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rowBlock, rightSlice_single]
  choose xs hxsI hxs using key
  refine ⟨Matrix.of fun a y => xs a.2 y.2 a.1 y.1, fun a y => hxsI _ _ _ _, ?_⟩
  have hB₁ := tensMat_fixedY_piScale C α SY TX d
  have hB₂ : tensMat (bitPencil ε (fun l => piScale d (fixedYPencil C α SY l))) (optLetter SX) =
      (tensMat N₂ (optLetter SY)).submatrix (swapIndex t QY PX) (swapIndex t QY PX) := by
    rw [bitPencil_fixedY C α α' SY d ε hYa hXa]
    exact tensMat_fixedY_piScale C α' SY SX _
  refine Matrix.ext fun ⟨x, i⟩ ⟨v, j⟩ => ?_
  obtain ⟨⟨t₁, u⟩, rfl⟩ := finProdFinEquiv.surjective x
  have h1 := congrFun (congrFun (hxs i j) (t₁, u)) v
  rw [rk_rowSel_mul_mul_repeatCol] at h1
  rw [copyDiag_mul_apply]
  change _ = piPow (b : ℤ) * ((Ring.inverse (tensMat (bitPencil ε
    (fun l => piScale d (fixedYPencil C α SY l))) (optLetter SX)) *
      selCol (fun v => finProdFinEquiv (c, v)) :
        Matrix (Fin (t * QY) × Fin PX) (Fin QY × Fin PX) (Laur K)) (finProdFinEquiv (t₁, u), i)
          (v, j))
  rw [mul_selCol_apply, hB₂, inverse_submatrix_equiv]
  simp only [Matrix.of_apply, submatrix_apply, swapIndex, Equiv.coe_fn_mk,
    Equiv.symm_apply_apply]
  rw [← h1, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ⟨k, w⟩ _ => ?_
  rw [rk_rowSel_mul_mul_colSel, one_mul]
  simp only [rowFull, Matrix.of_apply, rowBlock, rightSlice_single]
  rw [hB₁, inverse_submatrix_equiv]
  simp only [submatrix_apply, swapIndex, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  rfl

end

end Counting.ProbePair
