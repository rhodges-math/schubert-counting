module

public import SchubertCounting.Paper.CountingPrimeBounds
public import SchubertCounting.Paper.CountingPrimeAnchor
public import SchubertCounting.Paper.CountingPrimeMin
public import SchubertCounting.Paper.CountingDigitsTrialRange
public import SchubertCounting.Paper.CountingLabelDegree
public import SchubertCounting.Paper.CountingVectorsCostsInt

/-!
# `E_0` is integral on `V_*`

For the remaining generators, `π^M H` is integral with determinant order `sM + δ`. Thus every
entry of `(π^M H)⁻¹`, and hence of `H⁻¹`, has order at least `-2sM`, which gives the required
integrality on all generators.

For `primeData` over `𝔽_p` (the product bounds at the costs, `p ∤ γ`):
* `Counting.intAt_rawMat_primeData`, `Counting.intAt_obsMat_primeData`: entry orders of `A_f`, `E_0`
  at least `-M` with `M = L c₀ + β`;
* `Counting.monoWt_le_card`, `Counting.monoWt_le_sq`: `δ ≤ |J| ∑ |κ_i| ≤ sM`, since each term of
  the anchor determinant `Δ₀` is a product of `|J| ≤ s` entries of `M(q)`, each of cost at most
  `∑ |κ_i|` (the entries are multiaffine), and `M` bounds the costs of the anchor inputs;
* `Counting.intAt_inv_of_ordDet`: `H⁻¹` has entry orders at least `-(δ + (s-1)M)`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix MvPolynomial

section Inv

variable {D : Type*} [DivisionRing D] {s : ℕ}

/-- **Entry orders of `H⁻¹`**: if `H` has entry orders at least `-M` and `orddet H = δ`, then
`H⁻¹` has entry orders at least `-(δ + (s-1)M)`. -/
theorem intAt_inv_of_ordDet {H Hi : Matrix (Fin s) (Fin s) (Laur D)} {M δ : ℤ} (hH : IntAt M H)
    (hd : IsOrdDet H δ) (hi : Hi * H = 1) : IntAt (δ + (s - 1) * M) Hi := by
  have hN : IsIntMat ((diagonal fun _ => (piPow M : Laur D)) * H) := fun i j => by
    rw [diagonal_mul]; exact hH i j
  have hdN := hd.scale M
  rw [Fintype.card_fin] at hdN
  have hNi : (Hi * diagonal fun _ => (piPow (-M) : Laur D)) *
      ((diagonal fun _ => (piPow M : Laur D)) * H) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diag_piPow_mul]
    simp only [neg_add_cancel, piPow_zero, diagonal_one, Matrix.one_mul]
    exact hi
  have h := isIntMat_piDiag_inv hN hdN hNi
  intro i j
  have e := h i j
  rw [diagonal_mul, mul_diagonal, ← mul_assoc, ← piPow_comm (-M), ← mul_assoc, piPow_mul]
    at e
  convert e using 2
  ring

end Inv

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} (L : Label n (numParams a a' z))
  (κ : Fin (numParams a a' z) → ℤ)

/-- **`δ ≤ |J| ∑ |κ_i|`**: every exponent of a monomial of `Δ₀` is at most `|J|`. -/
theorem monoWt_le_card {m₀ : Fin (numParams a a' z) →₀ ℕ}
    (hm : m₀ ∈ (anchorDetZ a a' z L).support) :
    monoWt a a' z κ m₀ ≤ Fintype.card (AllowedPos z) * ∑ i, |κ i| := by
  rw [support_anchorDetZ] at hm
  unfold monoWt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hdeg : m₀ i ≤ Fintype.card (AllowedPos z) :=
    (monomial_le_degreeOf i hm).trans (degreeOf_det_rows_le a a' z _ i)
  rw [nsmul_eq_mul]
  calc (m₀ i : ℤ) * κ i ≤ m₀ i * |κ i| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
    _ ≤ Fintype.card (AllowedPos z) * |κ i| :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg) (abs_nonneg _)

variable {k : Type} [Field k] {s m t : ℕ} (eS : PrimeVar a' z ≃ Fin s)
  (eF : PrimeInc a' z ≃ Fin m) (eO : LowerPos n ≃ Fin t) (τ : LowerPos n → ℤ) (gs : ℤ)
  {c₀ β : ℤ}

/-- **`δ ≤ sM`**: each term of the scalar determinant uses `|J| ≤ s` anchor entries of
cost at most `M`. -/
theorem monoWt_le_sq (e : PrimeVar a' z ≃ Fin s) {m₀ : Fin (numParams a a' z) →₀ ℕ}
    (hm : m₀ ∈ (anchorDetZ a a' z L).support) {M : ℤ} (hM : ∑ i, |κ i| ≤ M) :
    monoWt a a' z κ m₀ ≤ s * M := by
  have hJ : Fintype.card (AllowedPos z) ≤ s := by
    rw [← Fintype.card_congr (allowedEquiv a' z), ← Fintype.card_fin s, ← Fintype.card_congr e]
    exact Fintype.card_le_of_injective Sum.inl Sum.inl_injective
  have h0 : 0 ≤ M := (Finset.sum_nonneg fun i _ => abs_nonneg (κ i)).trans hM
  calc monoWt a a' z κ m₀ ≤ Fintype.card (AllowedPos z) * ∑ i, |κ i| := monoWt_le_card L κ hm
    _ ≤ (Fintype.card (AllowedPos z) : ℤ) * M := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
    _ ≤ s * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) h0

/-- `H` at `π^{κ_i} U_i`, `y = 1`. -/
theorem primeSqPoly_map_low :
    (primeSqPoly a a' z L k).map (lowEvalHom (primeA κ)) =
      (chartCols a' z).sq (shearX a z (lowEvalHom (primeA κ) ∘ xLetter a z k)) (fun _ => 1)
        (fun w => (anchorRows z L (allowedEquiv a' z w)).row)
        (fun w => (anchorRows z L (allowedEquiv a' z w)).col) := by
  rw [primeSqPoly, ColSystem.sq_map, shearX, shearList_map, map_one]
  rfl

/-- **Entry orders of `A_f`** for `primeData`. -/
theorem intAt_rawMat_primeData (hc₀ : 0 ≤ c₀) (ha : ∀ i, -primeA κ i ≤ c₀)
    (hb : ∀ f, |primeIncCost a a' z κ f| ≤ β) (f : Fin m) :
    IntAt ((insertionWord a).length * c₀ + β) ((primeData L k eS eF κ τ gs).rawMat k f) := by
  have hL0 : 0 ≤ ((insertionWord a).length : ℤ) * c₀ := mul_nonneg (Nat.cast_nonneg _) hc₀
  have hH := intAt_incBlock (chartCols a' z)
    (intAt_sq (chartCols a' z) hL0 (intAt_shearX_low (k := k) κ hc₀ ha)
      (fun w => (anchorRows z L (allowedEquiv a' z w)).row)
      (fun w => (anchorRows z L (allowedEquiv a' z w)).col)) (eF.symm f)
  rw [← primeSqPoly_map_low] at hH
  intro i j
  have hval : (primeData L k eS eF κ τ gs).rawMat k f i j =
      piPow (primeIncCost a a' z κ (eF.symm f)) * (chartCols a' z).incBlock
        ((primeSqPoly a a' z L k).map (lowEvalHom (primeA κ))) (eF.symm f) (eS.symm i)
        (eS.symm j) := by
    show piPow _ * ncEval ((constL k _).comp (algebraMap k k)) (letterL k _ (primeA κ)) _ = _
    rw [constL_comp_id, ← ncEvalHom_apply (constL k _) _ constL_commute]
    congr 1
    show lowEvalHom (primeA κ) ((chartCols a' z).incBlock (primeSqPoly a a' z L k) (eF.symm f)
      (eS.symm i) (eS.symm j)) = _
    simp only [ColSystem.incBlock, Matrix.map_apply]
    split_ifs
    · rfl
    · exact map_zero _
  rw [hval, ← mul_assoc, piPow_mul, show (insertionWord a).length * c₀ + β +
    primeIncCost a a' z κ (eF.symm f) = (β + primeIncCost a a' z κ (eF.symm f)) +
      (insertionWord a).length * c₀ by ring, ← piPow_mul, mul_assoc]
  exact isIntL_mul (isIntL_piPow (by linarith [(abs_le.mp (hb (eF.symm f))).1])) (hH _ _)

/-- **Entry orders of `E_0`** for `primeData`. -/
theorem intAt_obsMat_primeData (hc₀ : 0 ≤ c₀) (ha : ∀ i, -primeA κ i ≤ c₀)
    (hβ : ∀ e, |primeObsExp a a' z L κ τ e| ≤ β) :
    IntAt ((insertionWord a).length * c₀ + β) ((primeData L k eS eF κ τ gs).obsMat
      (primeObs k eS eO) fun i => primeObsExp a a' z L κ τ (eO.symm i)) := by
  have hX := intAt_obs (chartCols a' z) (intAt_shearX_low (k := k) κ hc₀ ha)
    LowerPos.row LowerPos.col
  have hmap : (primeObsPoly a a' z k).map (lowEvalHom (primeA κ)) = (chartCols a' z).obs
      (shearX a z (lowEvalHom (primeA κ) ∘ xLetter a z k)) LowerPos.row LowerPos.col := by
    rw [primeObsPoly, ColSystem.obs_map, shearX, shearList_map]
    rfl
  rw [← hmap] at hX
  intro i j
  have hval : (primeData L k eS eF κ τ gs).obsMat (primeObs k eS eO)
      (fun i => primeObsExp a a' z L κ τ (eO.symm i)) i j =
      piPow (primeObsExp a a' z L κ τ (eO.symm i)) *
        (primeObsPoly a a' z k).map (lowEvalHom (primeA κ)) (eO.symm i) (eS.symm j) := by
    show piPow _ * ncEval (constL k _) (letterL k _ (primeA κ)) _ = _
    rw [← ncEvalHom_apply (constL k _) _ constL_commute]
    rfl
  rw [hval, ← mul_assoc, piPow_mul, show (insertionWord a).length * c₀ + β +
    primeObsExp a a' z L κ τ (eO.symm i) = (β + primeObsExp a a' z L κ τ (eO.symm i)) +
      (insertionWord a).length * c₀ by ring, ← piPow_mul, mul_assoc]
  exact isIntL_mul (isIntL_piPow (by linarith [(abs_le.mp (hβ (eO.symm i))).1])) (hX _ _)

end Counting
