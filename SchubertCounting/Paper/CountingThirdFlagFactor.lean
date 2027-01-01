module

public import SchubertCounting.Paper.CountingThirdFlag
public import SchubertCounting.FlagVarieties.Foundations.TypeA.MatrixBruhatDecomposition

/-!
# The factorization (4.3)

Over a field `K`, a matrix `T` whose bottom left square minors are nonzero factors as
`T = U P_{w₀} τ V` with `U, V` upper unitriangular and `τ` diagonal (`exists_thirdFlag_factor`).
The paper obtains this by elimination from the bottom left corner. We take the elimination of the
copied matrix Bruhat decomposition, `T = B P_w C` with `B, C` invertible upper triangular
(`FlagVarieties.Foundations.TypeA.exists_upper_perm_upper_of_det_ne_zero`), and read off
`w = w₀` from the minors: the bottom left `j × j` minor of `B P_w C` is a product of three
minors, the middle one of `P_w`, which vanishes unless `w` maps `{0, …, j - 1}` into the bottom
`j` rows (`perm_eq_rev_of_minors`). The factorization is unique over any ring of blocks
(`thirdFlag_factor_unique`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ}

/-- The bottom rows `n - j, …, n - 1`. -/
def botRows (j : ℕ) (hj : j ≤ n) : Fin j → Fin n := fun r => ⟨n - j + r.val, by omega⟩

/-- The left columns `0, …, j - 1`. -/
def leftCols (j : ℕ) (hj : j ≤ n) : Fin j → Fin n := fun c => ⟨c.val, by omega⟩

/-- The bottom left `j × j` minor of `T`. -/
def bottomLeftMinor {K : Type*} [Field K] (T : Matrix (Fin n) (Fin n) K) (j : ℕ) (hj : j ≤ n) :
    K :=
  (T.submatrix (botRows j hj) (leftCols j hj)).det

section Field

variable {K : Type*} [Field K]

/-- Restricting a product with an upper triangular left factor to the bottom rows. -/
theorem submatrix_upper_mul {j : ℕ} (hj : j ≤ n) {m : Type*} (B : Matrix (Fin n) (Fin n) K)
    (hB : IsUpper B) (M : Matrix (Fin n) m K) (f : Fin j → m) :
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
theorem submatrix_mul_upper {j : ℕ} (hj : j ≤ n) {m : Type*} (M : Matrix m (Fin n) K)
    (C : Matrix (Fin n) (Fin n) K) (hC : IsUpper C) (g : Fin j → m) :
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

/-- If all bottom left minors of `B P_w C` are nonzero, with `B, C` upper triangular, then `w`
is the reversal. -/
theorem perm_eq_rev_of_minors {B C : Matrix (Fin n) (Fin n) K} (hB : IsUpper B) (hC : IsUpper C)
    (w : Equiv.Perm (Fin n))
    (h : ∀ j (hj : j ≤ n), bottomLeftMinor (B * permBlock w * C) j hj ≠ 0) :
    w = Fin.revPerm := by
  have hge : ∀ c : Fin n, n - 1 - c.val ≤ (w c).val := by
    intro c
    by_contra hlt
    have hj : c.val + 1 ≤ n := c.isLt
    apply h (c.val + 1) hj
    rw [bottomLeftMinor, submatrix_mul_upper hj _ C hC, submatrix_upper_mul hj B hB,
      Matrix.det_mul, Matrix.det_mul]
    have hP : ((permBlock w : Matrix (Fin n) (Fin n) K).submatrix (botRows (c.val + 1) hj)
        (leftCols (c.val + 1) hj)).det = 0 := by
      refine Matrix.det_eq_zero_of_column_eq_zero (⟨c.val, by omega⟩ : Fin (c.val + 1))
        fun r => ?_
      simp only [Matrix.submatrix_apply, permBlock_apply, botRows, leftCols]
      rw [ite_eq_right]
      intro he
      have := congrArg Fin.val he
      simp at this
      omega
    rw [hP, mul_zero, zero_mul]
  have hsum : ∑ c : Fin n, (n - 1 - c.val) = ∑ c : Fin n, (w c).val := by
    calc ∑ c : Fin n, (n - 1 - c.val) = ∑ c : Fin n, (Fin.revPerm c).val :=
          Finset.sum_congr rfl fun c _ => by rw [Fin.revPerm_apply, Fin.val_rev]; omega
      _ = ∑ c : Fin n, c.val := Equiv.sum_comp _ (fun c : Fin n => c.val)
      _ = ∑ c : Fin n, (w c).val := (Equiv.sum_comp w (fun c : Fin n => c.val)).symm
  have heq := (Finset.sum_eq_sum_iff_of_le (fun c _ => hge c)).mp hsum
  ext c
  rw [Fin.revPerm_apply, Fin.val_rev, ← heq c (Finset.mem_univ _)]
  omega

/-- **The factorization (4.3).** If the bottom left square minors of `T` are nonzero, then
`T = U P_{w₀} τ V` with `U, V` upper unitriangular and `τ` diagonal with nonzero entries. -/
theorem exists_thirdFlag_factor (T : Matrix (Fin n) (Fin n) K)
    (hT : ∀ j (hj : j ≤ n), bottomLeftMinor T j hj ≠ 0) :
    ∃ U τ V : Matrix (Fin n) (Fin n) K, IsUpperUni U ∧ IsDiagUnit τ ∧ IsUpperUni V ∧
      T = U * permBlock Fin.revPerm * τ * V := by
  have hdet : T.det ≠ 0 := by
    have h := hT n le_rfl
    rwa [bottomLeftMinor, show T.submatrix (botRows n le_rfl) (leftCols n le_rfl) = T by
      ext r c; simp [botRows, leftCols]] at h
  obtain ⟨B, C, w, hB, hC, huB, huC, he⟩ :=
    FlagVarieties.Foundations.TypeA.exists_upper_perm_upper_of_det_ne_zero n T hdet
  have hBu : IsUpper B := fun r c h => hB h
  have hCu : IsUpper C := fun r c h => hC h
  have hpiv : (FlagVarieties.Foundations.pivotMatrix (K := K) w) = permBlock w := by
    ext r c
    simp [FlagVarieties.Foundations.pivotMatrix, permBlock_apply, eq_comm]
  rw [hpiv] at he
  have hw : w = Fin.revPerm := perm_eq_rev_of_minors hBu hCu w (by rw [← he]; exact hT)
  subst hw
  have hdiag : ∀ (M : Matrix (Fin n) (Fin n) K), M.IsUpperTriangular → IsUnit M →
      ∀ k, M k k ≠ 0 := by
    intro M hM hu k
    have h1 : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hu).ne_zero
    rw [Matrix.det_of_isUpperTriangular hM] at h1
    exact Finset.prod_ne_zero_iff.mp h1 k (Finset.mem_univ _)
  have hBd := hdiag B hB huB
  have hCd := hdiag C hC huC
  obtain ⟨D', hD', hDP⟩ := diag_mul_permBlock (Q := K)
    (D := Matrix.diagonal fun k => B k k)
    ⟨fun r c h => Matrix.diagonal_apply_ne _ h, fun k => by
      rw [Matrix.diagonal_apply_eq]; exact (hBd k).isUnit⟩ Fin.revPerm
  refine ⟨B * Matrix.diagonal fun k => (B k k)⁻¹, D' * Matrix.diagonal fun k => C k k,
    (Matrix.diagonal fun k => (C k k)⁻¹) * C, ⟨fun r c h => ?_, fun k => ?_⟩,
    ⟨fun r c h => ?_, fun k => ?_⟩, ⟨fun r c h => ?_, fun k => ?_⟩, ?_⟩
  · rw [Matrix.mul_diagonal, hBu r c h, zero_mul]
  · rw [Matrix.mul_diagonal, mul_inv_cancel₀ (hBd k)]
  · rw [Matrix.mul_diagonal, hD'.1 r c h, zero_mul]
  · rw [Matrix.mul_diagonal]
    exact (hD'.2 k).mul (hCd k).isUnit
  · rw [Matrix.diagonal_mul, hCu r c h, mul_zero]
  · rw [Matrix.diagonal_mul, inv_mul_cancel₀ (hCd k)]
  · have hB' : B = (B * Matrix.diagonal fun k => (B k k)⁻¹) * Matrix.diagonal fun k => B k k := by
      ext r c
      rw [Matrix.mul_diagonal, Matrix.mul_diagonal, mul_assoc, inv_mul_cancel₀ (hBd c), mul_one]
    have hC' : C = (Matrix.diagonal fun k => C k k) *
        ((Matrix.diagonal fun k => (C k k)⁻¹) * C) := by
      ext r c
      rw [Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc, mul_inv_cancel₀ (hCd r),
        one_mul]
    rw [he]
    conv_lhs => rw [hB', hC']
    rw [Matrix.mul_assoc _ (Matrix.diagonal fun k => B k k), hDP]
    simp only [Matrix.mul_assoc]

end Field

/-- **Uniqueness of the factorization (4.3)**, over any ring of blocks. -/
theorem thirdFlag_factor_unique {Q : Type*} [Ring Q] {U U' τ τ' V V' : Matrix (Fin n) (Fin n) Q}
    (hU : IsUpperUni U) (hU' : IsUpperUni U') (hτ : IsDiagUnit τ) (hτ' : IsDiagUnit τ')
    (hV : IsUpperUni V) (hV' : IsUpperUni V')
    (h : U * permBlock Fin.revPerm * τ * V = U' * permBlock Fin.revPerm * τ' * V') :
    U = U' ∧ τ = τ' ∧ V = V' := by
  set P : Matrix (Fin n) (Fin n) Q := permBlock Fin.revPerm
  obtain ⟨Ui, hUi, hl, hr⟩ := hU'.inUpperBorel.exists_inv
  obtain ⟨W, hW, hWl, hWr⟩ := (hτ.inUpperBorel.mul hV.inUpperBorel).exists_inv
  have hPP : P * P = 1 := permBlock_rev_mul_self
  have hM : Ui * U = P * (τ' * V' * W) * P := by
    have h1 : Ui * U * P * (τ * V) * W = Ui * U' * P * τ' * V' * W := by
      rw [show Ui * U * P * (τ * V) * W = Ui * (U * P * τ * V) * W by
        simp only [Matrix.mul_assoc], h]
      simp only [Matrix.mul_assoc]
    rw [hl, Matrix.one_mul, Matrix.mul_assoc _ (τ * V) W, hWr, Matrix.mul_one] at h1
    calc Ui * U = Ui * U * P * P := by rw [Matrix.mul_assoc _ P P, hPP, Matrix.mul_one]
      _ = P * τ' * V' * W * P := by rw [h1]
      _ = P * (τ' * V' * W) * P := by simp only [Matrix.mul_assoc]
  have hMup : IsUpper (Ui * U) := hUi.1.mul hU.1
  have hβ : IsUpper (τ' * V' * W) := ((hτ'.inUpperBorel.mul hV'.inUpperBorel).mul hW).1
  have hMlow : ∀ r c : Fin n, r < c → (Ui * U) r c = 0 := fun r c hrc => by
    rw [hM, permBlock_mul_mul_permBlock_apply]
    exact hβ _ _ (by simpa using hrc)
  have hUik : ∀ k, Ui k k = 1 := fun k => by
    have := IsUpper.mul_apply_self hUi.1 hU'.1 k
    rw [hl, Matrix.one_apply_eq, hU'.2 k, mul_one] at this
    exact this.symm
  have hM1 : Ui * U = 1 := by
    ext r c
    rcases lt_trichotomy r c with hrc | rfl | hrc
    · rw [hMlow r c hrc, Matrix.one_apply_ne hrc.ne]
    · rw [IsUpper.mul_apply_self hUi.1 hU.1, hUik, hU.2, mul_one, Matrix.one_apply_eq]
    · rw [hMup r c hrc, Matrix.one_apply_ne hrc.ne']
  have hUU : U = U' := by
    rw [← Matrix.one_mul U, ← hr, Matrix.mul_assoc, hM1, Matrix.mul_one]
  subst hUU
  have h2 : τ * V = τ' * V' := by
    have h3 : Ui * (U * P * τ * V) = Ui * (U * P * τ' * V') := by rw [h]
    simp only [← Matrix.mul_assoc] at h3
    rw [hl, Matrix.one_mul] at h3
    have h4 : P * (P * τ * V) = P * (P * τ' * V') := by rw [h3]
    simp only [← Matrix.mul_assoc] at h4
    rwa [hPP, Matrix.one_mul, Matrix.one_mul] at h4
  have hττ : τ = τ' := by
    ext r c
    by_cases hrc : r = c
    · subst hrc
      have := congrFun (congrFun h2 r) r
      rwa [IsUpper.mul_apply_self (hτ.inUpperBorel.1) hV.1,
        IsUpper.mul_apply_self (hτ'.inUpperBorel.1) hV'.1, hV.2, hV'.2, mul_one, mul_one] at this
    · rw [hτ.1 r c hrc, hτ'.1 r c hrc]
  subst hττ
  obtain ⟨τi, -, hτl, -⟩ := hτ.inUpperBorel.exists_inv
  refine ⟨rfl, rfl, ?_⟩
  rw [← Matrix.one_mul V, ← hτl, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, hτl, Matrix.one_mul]

end Counting
