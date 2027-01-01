module

public import SchubertCounting.Paper.CountingThirdFlagFactor

/-! # Bottom left corners of the opposite factorization

Over any ring `Q` of blocks, let `g = U P_{w₀} τ V` as in (4.3). The bottom left corner of `g` of
size `j` is `U' A V'` (`corner_eq_mul`), where `U'`, `V'` are the corresponding squares of `U`,
`V` and `A = revDiag τ j` is the reversal of the first `j` diagonal blocks of `τ`. Hence every
left inverse of the corner of size `k + 1` has bottom left block `τ_k⁻¹`
(`corner_inv_bottomLeft`): the inverse corner has bottom left block `τ_k⁻¹` by (4.3)
(zero-based: `τ_k` with `k` counted from `1` is `τ` at index `k - 1`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- Restricting a product with an upper triangular left factor to the bottom rows. -/
theorem botRows_upper_mul {j : ℕ} (hj : j ≤ n) {m : Type*} (B : Matrix (Fin n) (Fin n) Q)
    (hB : IsUpper B) (M : Matrix (Fin n) m Q) (f : Fin j → m) :
    (B * M).submatrix (botRows j hj) f =
      B.submatrix (botRows j hj) (botRows j hj) * M.submatrix (botRows j hj) f := by
  ext r c
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective (botRows j hj) (fun x y h => by
    simpa [botRows, Fin.ext_iff] using h) _ _ (fun x hx => ?_) (fun x => rfl)).symm
  have : x.val < n - j := by
    by_contra h
    exact hx ⟨⟨x.val - (n - j), by omega⟩, Fin.ext (by simp [botRows]; omega)⟩
  rw [hB _ _ (by simp [botRows, Fin.lt_def]; omega), zero_mul]

/-- Restricting a product with an upper triangular right factor to the left columns. -/
theorem leftCols_mul_upper {j : ℕ} (hj : j ≤ n) {m : Type*} (M : Matrix m (Fin n) Q)
    (C : Matrix (Fin n) (Fin n) Q) (hC : IsUpper C) (g : Fin j → m) :
    (M * C).submatrix g (leftCols j hj) =
      M.submatrix g (leftCols j hj) * C.submatrix (leftCols j hj) (leftCols j hj) := by
  ext r c
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective (leftCols j hj) (fun x y h => by
    simpa [leftCols, Fin.ext_iff] using h) _ _ (fun x hx => ?_) (fun x => rfl)).symm
  have : j ≤ x.val := by
    by_contra h
    exact hx ⟨⟨x.val, by omega⟩, Fin.ext (by simp [leftCols])⟩
  rw [hC _ _ (by simp [leftCols, Fin.lt_def]; omega), mul_zero]

/-- A square of an upper unitriangular matrix on increasing indices is upper unitriangular. -/
theorem IsUpperUni.submatrix {U : Matrix (Fin n) (Fin n) Q} (hU : IsUpperUni U) {j : ℕ}
    {f : Fin j → Fin n} (hf : StrictMono f) : IsUpperUni (U.submatrix f f) :=
  ⟨fun _ _ h => hU.1 _ _ (hf h), fun k => hU.2 (f k)⟩

/-- The bottom rows are increasing. -/
theorem botRows_strictMono {j : ℕ} (hj : j ≤ n) : StrictMono (botRows j hj) := fun a b h => by
  simp only [botRows, Fin.lt_def] at h ⊢
  omega

/-- The left columns are increasing. -/
theorem leftCols_strictMono {j : ℕ} (hj : j ≤ n) : StrictMono (leftCols j hj) := fun a b h => by
  rw [Fin.lt_def] at h ⊢
  exact h

/-- The reversal of the first `j` diagonal blocks of `τ`: the block `τ_c` at `(j - 1 - c, c)`. -/
def revDiag (τ : Matrix (Fin n) (Fin n) Q) (j : ℕ) (hj : j ≤ n) : Matrix (Fin j) (Fin j) Q :=
  fun r c => if r.val + c.val + 1 = j then τ (leftCols j hj c) (leftCols j hj c) else 0

/-- The bottom left corner of `P_{w₀} τ` is the reversal of the first diagonal blocks. -/
theorem corner_permBlock_mul {τ : Matrix (Fin n) (Fin n) Q} (hτ : IsDiagUnit τ) {j : ℕ}
    (hj : j ≤ n) :
    (permBlock Fin.revPerm * τ).submatrix (botRows j hj) (leftCols j hj) = revDiag τ j hj := by
  ext r c
  rw [Matrix.submatrix_apply, permBlock_mul_apply, Fin.revPerm_symm, revDiag]
  by_cases h : r.val + c.val + 1 = j
  · simp only [h, ↓reduceIte]
    congr 1
    ext
    simp only [Fin.revPerm_apply, Fin.val_rev, botRows, leftCols]
    omega
  · simp only [h, ↓reduceIte]
    refine hτ.1 _ _ fun e => h ?_
    have := congrArg Fin.val e
    simp only [Fin.revPerm_apply, Fin.val_rev, botRows, leftCols] at this
    omega

/-- **The corners of (4.3).** The bottom left corner of `U P_{w₀} τ V` of size `j` is the product
of the bottom square of `U`, the reversal of the first `j` blocks of `τ`, and the left square of
`V`. -/
theorem corner_eq_mul {U τ V : Matrix (Fin n) (Fin n) Q} (hU : IsUpperUni U)
    (hτ : IsDiagUnit τ) (hV : IsUpperUni V) {j : ℕ} (hj : j ≤ n) :
    (U * permBlock Fin.revPerm * τ * V).submatrix (botRows j hj) (leftCols j hj) =
      U.submatrix (botRows j hj) (botRows j hj) * revDiag τ j hj *
        V.submatrix (leftCols j hj) (leftCols j hj) := by
  rw [Matrix.mul_assoc U, Matrix.mul_assoc U, botRows_upper_mul hj U hU.1,
    leftCols_mul_upper hj _ V hV.1, corner_permBlock_mul hτ,
    Matrix.mul_assoc]

/-- **The inverse corner.** If `W` is a left inverse of the bottom left corner of size
`k + 1` of `g = U P_{w₀} τ V`, then the bottom left block of `W` is the inverse of `τ_k`. -/
theorem corner_inv_bottomLeft {U τ V : Matrix (Fin n) (Fin n) Q} (hU : IsUpperUni U)
    (hτ : IsDiagUnit τ) (hV : IsUpperUni V) {k : ℕ} (hk : k + 1 ≤ n)
    {W : Matrix (Fin (k + 1)) (Fin (k + 1)) Q}
    (hW : W * (U * permBlock Fin.revPerm * τ * V).submatrix (botRows (k + 1) hk)
      (leftCols (k + 1) hk) = 1) :
    W (Fin.last k) 0 * τ ⟨k, by omega⟩ ⟨k, by omega⟩ = 1 := by
  rw [corner_eq_mul hU hτ hV] at hW
  set U' := U.submatrix (botRows (k + 1) hk) (botRows (k + 1) hk)
  set V' := V.submatrix (leftCols (k + 1) hk) (leftCols (k + 1) hk)
  have hU' : IsUpperUni U' := hU.submatrix (botRows_strictMono hk)
  have hV' : IsUpperUni V' := hV.submatrix (leftCols_strictMono hk)
  obtain ⟨Vi, hVi, -, hr⟩ := hV'.inUpperBorel.exists_inv
  have hA : W * U' * revDiag τ (k + 1) hk = Vi := by
    calc W * U' * revDiag τ (k + 1) hk = W * U' * revDiag τ (k + 1) hk * (V' * Vi) := by
          rw [hr, Matrix.mul_one]
      _ = (W * (U' * revDiag τ (k + 1) hk * V')) * Vi := by simp only [Matrix.mul_assoc]
      _ = Vi := by rw [hW, Matrix.one_mul]
  have hViLast : Vi (Fin.last k) (Fin.last k) = 1 := by
    have := hV'.1.mul_apply_self hVi.1 (Fin.last k)
    rw [hr, hV'.2, one_mul, Matrix.one_apply_eq] at this
    exact this.symm
  have hWU : (W * U') (Fin.last k) 0 = W (Fin.last k) 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · rw [hU'.2, mul_one]
    · intro i _ hi
      rw [hU'.1 i 0 (Fin.pos_iff_ne_zero.mpr hi), mul_zero]
    · simp
  have hcol : (W * U' * revDiag τ (k + 1) hk) (Fin.last k) (Fin.last k) =
      (W * U') (Fin.last k) 0 * τ ⟨k, by omega⟩ ⟨k, by omega⟩ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · have h0 : (0 : Fin (k + 1)).val + (Fin.last k).val + 1 = k + 1 := by simp
      simp only [revDiag, h0, ↓reduceIte]
      rfl
    · intro t _ ht
      have ht' : 0 < t.val := by
        have := Fin.pos_iff_ne_zero.mpr ht
        rwa [Fin.lt_def] at this
      have h1 : ¬ t.val + (Fin.last k).val + 1 = k + 1 := by
        simp only [Fin.val_last]
        omega
      simp only [revDiag, h1, ↓reduceIte, mul_zero]
    · simp
  rw [← hWU, ← hcol, hA, hViLast]

end Counting
