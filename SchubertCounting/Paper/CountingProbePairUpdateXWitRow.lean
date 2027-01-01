module

public import SchubertCounting.Paper.CountingProbePairUpdateXWitCol

/-! # The second witness after substituting `S_Y` (proof of Proposition 8.35, (8.39))

Lemma 8.21 over `E` gives an integral `y` with `y (C ⊗ Id_p) = π^b (e_r^T ⊗ Id_p) M_ε(S_X)⁻¹`
(8.22). For each `i, j ≤ p`, row `i` times `Id_t ⊗ e_j` is (8.39); with the pencil `N` of
`x_witness_col` and `Q = (Id_t ⊗ e_1; Id_t ⊗ e_j)`, `P = (e_r^T ⊗ Id_{h_X}, 0)`,
`η_r = (0, π^b (e_r^T ⊗ e_i^T))`, Lemma 8.31 (ii) gives an integral solution after substituting
`S_Y` (`two_solves_dsum_row`); placing the `p²` solutions at the positions `(i, j)` gives an
integral solution of the second equation of (8.22) for `π^d A_α(·, S_Y)` at `T_X`
(`x_witness_row`).
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve CentralMultivar

noncomputable section

variable {K : Type} [Field K] {mF mG h nX nY t s sY : ℕ}

local notation "PX" => (mF + 2) * nX
local notation "QY" => (mG + 2) * nY

/-- **The second witness of (8.22) at `S_Y`** (proof of Proposition 8.35, (8.39)). Under the
hypotheses of `x_witness_col`, for `B = π^d A_α(·, S_Y)` and the rows `ρ u = (r, u)`, the
equation `y (C ⊗ Id_p) = π^b (e_r^T ⊗ Id_{qp}) B_ε(S_X)⁻¹` of (8.22), with `C` formed from
`B(T_X)`, has an integral solution. -/
theorem x_witness_row (R : YAlgebra K mF mG h)
    {TX : Fin mF → Matrix (Fin nX) (Fin nX) K} (eX : Fin nX)
    {TY : Fin mG → Matrix (Fin nY) (Fin nY) K} (eY : Fin nY)
    (hPX : OutputPreservation R.E TX s h) (hBitX : BitBound R.E mF h t) (ht : 1 ≤ t)
    (hts : t ≤ s) (hPY : OutputPreservation K TY sY h) (hdt : t * nX + t * PX + t ≤ sY)
    (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K) (α α' : Fin mF ⊕ Fin mG → ℤ)
    (ε : Option (Fin mF) → Bool) (hYa : ∀ j, α' (.inr j) = α (.inr j))
    (hXa : ∀ i, α' (.inl i) + (ε none).toNat = α (.inl i) + (ε (some i)).toNat) (d : ℤ)
    (hGM : IsUnit (genEval (fun l => piScale d (firstListPencil C α R.Y l)) h)) (r : Fin t)
    (b : ℕ) (hb : t ≤ b) :
    ∃ y : Matrix (Fin QY × Fin PX) ((Fin nX × Fin QY) × Fin PX) (Laur K), IsIntMat y ∧
      y * copyDiag (colFull (fun l => piScale d (fixedYPencil C α (probeTuple TY eY) l)) TX
        (fun u => finProdFinEquiv (r, u)) eX) =
      piScale (b : ℤ) (selRow (fun u => finProdFinEquiv (r, u)) * Ring.inverse (tensMat
        (bitPencil ε (fun l => piScale d (fixedYPencil C α (probeTuple TY eY) l)))
          (optLetter (probeTuple TX eX)))) := by
  set SX := probeTuple TX eX
  set SY := probeTuple TY eY
  set M : Option (Fin mF) → Matrix (Fin t) (Fin t) (Laur R.E) :=
    fun l => piScale d (firstListPencil C α R.Y l)
  set N₁ := fun l => piScale d (fixedXPencil C α TX l)
  set N₂ := fun l => piScale (d + (ε none).toNat) (fixedXPencil C α' SX l)
  obtain ⟨hMε, -, ⟨y0, hy0I, hy0⟩⟩ := probe_factors (e := eX) hPX hBitX ht hts hGM ε
    (Pi.single r 1) (Pi.single r 1) b hb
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
  have key : ∀ i j : Fin PX, ∃ yij : Matrix (Fin QY) (Fin nX × Fin QY) (Laur K), IsIntMat yij ∧
      yij * (rankKronR (rowSel (fun k => finProdFinEquiv (r, k)) (1 : Laur K)) *
        Ring.inverse (tensMat N₁ (optLetter SY)) *
        rankKronR (colSel (fun t₂ => finProdFinEquiv (t₂, eX)))) =
      repeatRow (Pi.single (finProdFinEquiv (r, i)) (piPow (b : ℤ) : Laur K)) *
        Ring.inverse (tensMat N₂ (optLetter SY)) *
        rankKronR (colSel (fun t₂ => finProdFinEquiv (t₂, j))) := by
    intro i j
    refine (two_solves_dsum_row hPY eY R.letterSplit N₁ N₂ hN₁ hN₂ hdt _ _ _ _
      ⟨fun k => y0 i (k, j), fun k => hy0I _ _, ?_⟩).2.2
    rw [rowSel_map, colSel_map, colSel_map, single_map, map_one, mapL_piPow,
      single_vecMul_vecMul_colSel]
    funext t₂
    have h0 := congrFun (congrFun hy0 i) (t₂, j)
    rw [mul_copyDiag_apply] at h0
    simp only [piScale, Matrix.of_apply, repeatRow_single_mul] at h0
    simp only [Matrix.vecMul, dotProduct, rowSel_mul_mul_colSel, one_mul]
    change ∑ k, _ * Ring.inverse (evalLetters R.Y N₁) _ _ =
      _ * Ring.inverse (evalLetters R.Y N₂) _ _
    rw [hE₁, hE₂, inverse_submatrix_equiv, inverse_submatrix_equiv]
    simp only [submatrix_apply, Equiv.symm_apply_apply]
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [colBlock, leftSlice_single]
  choose ys hysI hys using key
  refine ⟨Matrix.of fun a y => ys a.2 y.2 a.1 y.1, fun a y => hysI _ _ _ _, ?_⟩
  have hB₁ := tensMat_fixedY_piScale C α SY TX d
  have hB₂ : tensMat (bitPencil ε (fun l => piScale d (fixedYPencil C α SY l))) (optLetter SX) =
      (tensMat N₂ (optLetter SY)).submatrix (swapIndex t QY PX) (swapIndex t QY PX) := by
    rw [bitPencil_fixedY C α α' SY d ε hYa hXa]
    exact tensMat_fixedY_piScale C α' SY SX _
  refine Matrix.ext fun ⟨u, i⟩ ⟨x, j⟩ => ?_
  obtain ⟨⟨t₂, v⟩, rfl⟩ := finProdFinEquiv.surjective x
  have h1 := congrFun (congrFun (hys i j) u) (t₂, v)
  rw [repeatRow_mul_mul_rk_colSel] at h1
  rw [mul_copyDiag_apply]
  change _ = piPow (b : ℤ) * ((selRow (fun u => finProdFinEquiv (r, u)) *
    Ring.inverse (tensMat (bitPencil ε (fun l => piScale d (fixedYPencil C α SY l)))
      (optLetter SX)) : Matrix (Fin QY × Fin PX) (Fin (t * QY) × Fin PX) (Laur K)) (u, i)
        (finProdFinEquiv (t₂, v), j))
  rw [selRow_mul_apply, hB₂, inverse_submatrix_equiv]
  simp only [Matrix.of_apply, submatrix_apply, swapIndex, Equiv.coe_fn_mk,
    Equiv.symm_apply_apply]
  rw [← h1, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ⟨k, w⟩ _ => ?_
  rw [rk_rowSel_mul_mul_colSel, one_mul]
  simp only [colFull, Matrix.of_apply, colBlock, leftSlice_single]
  rw [hB₁, inverse_submatrix_equiv]
  simp only [submatrix_apply, swapIndex, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  rfl

end

end Counting.ProbePair
