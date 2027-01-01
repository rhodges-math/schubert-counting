module

public import SchubertCounting.Paper.CountingPerturbCornerBlock

/-! # The rows of `U⁻¹`

Over any ring `Q` of blocks let `g = U P_{w₀} τ V` as in (4.3), and let `W = U⁻¹`. Then `W g =
P_{w₀} τ V`, so row `i` of `U⁻¹` has identity on its diagonal and kills the first `n - 1 - i`
columns of the target (`invU_mul_eq_zero`, zero-based). The entries to its right are found by
inverting the bottom left corner of size `n - 1 - i` (`invU_row`): with `k = n - 1 - i` and `C`
a right inverse of the bottom left corner of `g` of size `k`,

  `W_{i, n-k+r} = - ∑_c g_{i,c} C_{c,r}`.

This is the source of the denominators of the prefix fractions: the entries of `U⁻¹` are
polynomials in the entries of `g` divided by corner determinants.
-/

@[expose] public section

namespace Counting

open Matrix

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- The inverse of an upper unitriangular matrix is upper unitriangular. -/
theorem IsUpperUni.exists_inv_uni {U : Matrix (Fin n) (Fin n) Q} (hU : IsUpperUni U) :
    ∃ W : Matrix (Fin n) (Fin n) Q, IsUpperUni W ∧ W * U = 1 ∧ U * W = 1 := by
  obtain ⟨W, hW, hl, hr⟩ := hU.inUpperBorel.exists_inv
  refine ⟨W, ⟨hW.1, fun k => ?_⟩, hl, hr⟩
  have := IsUpper.mul_apply_self hW.1 hU.1 k
  rw [hl, Matrix.one_apply_eq, hU.2 k, mul_one] at this
  exact this.symm

/-- **Row `i` of `U⁻¹` kills the first `n - 1 - i` columns of the target.** -/
theorem invU_mul_eq_zero {U τ V W g : Matrix (Fin n) (Fin n) Q} (hτ : IsDiagUnit τ)
    (hV : IsUpperUni V) (hg : g = U * permBlock Fin.revPerm * τ * V) (hW : W * U = 1)
    (i c : Fin n) (hc : c.val + i.val + 1 < n) : (W * g) i c = 0 := by
  have e : W * g = permBlock Fin.revPerm * (τ * V) := by
    rw [hg, show W * (U * permBlock Fin.revPerm * τ * V) =
      W * U * (permBlock Fin.revPerm * (τ * V)) by simp only [Matrix.mul_assoc], hW,
      Matrix.one_mul]
  rw [e, permBlock_mul_apply, Fin.revPerm_symm, Matrix.mul_apply,
    Finset.sum_eq_single (Fin.revPerm i)]
  · refine mul_eq_zero_of_right _ (hV.1 _ _ ?_)
    simp only [Fin.revPerm_apply, Fin.lt_def, Fin.val_rev]
    omega
  · intro m _ hm
    rw [hτ.1 _ _ (Ne.symm hm), zero_mul]
  · simp

/-- **The entries of row `i` of `U⁻¹` to the right of the diagonal**: with
`k + i + 1 = n` and `C` a right inverse of the bottom left corner of `g` of size `k`,
`W_{i, n-k+r} = - ∑_c g_{i,c} C_{c,r}`. -/
theorem invU_row {U τ V W g : Matrix (Fin n) (Fin n) Q} (hτ : IsDiagUnit τ) (hV : IsUpperUni V)
    (hg : g = U * permBlock Fin.revPerm * τ * V) (hW : IsUpperUni W) (hWU : W * U = 1)
    (i : Fin n) {k : ℕ} (hk : k + i.val + 1 = n) {C : Matrix (Fin k) (Fin k) Q}
    (hC : g.submatrix (botRows k (by omega)) (leftCols k (by omega)) * C = 1) (r : Fin k) :
    W i (botRows k (by omega) r) =
      -∑ c : Fin k, g i (leftCols k (by omega) c) * C c r := by
  set w : Fin k → Q := fun r => W i (botRows k (by omega) r)
  set G := g.submatrix (botRows k (by omega)) (leftCols k (by omega))
  have hs : ∀ r : Fin k, botRows (k + 1) (n := n) (by omega) r.succ = botRows k (by omega) r :=
    fun r => by
      ext
      simp only [botRows, Fin.val_succ]
      omega
  have hi : botRows (k + 1) (n := n) (by omega) 0 = i := by
    ext
    simp only [botRows, Fin.val_zero]
    omega
  have hsplit : ∀ c' : Fin n, (W * g) i c' =
      g i c' + ∑ r : Fin k, W i (botRows k (by omega) r) * g (botRows k (by omega) r) c' := by
    intro c'
    rw [Matrix.mul_apply, ← Fintype.sum_of_injective (botRows (k + 1) (by omega))
      (botRows_strictMono _).injective
      (fun r => W i (botRows (k + 1) (by omega) r) * g (botRows (k + 1) (by omega) r) c')
      (fun m => W i m * g m c') (fun x hx => ?_) (fun x => rfl), Fin.sum_univ_succ, hi,
      hW.2 i, one_mul]
    · simp only [hs]
    · have : x.val < i.val := by
        by_contra h
        exact hx ⟨⟨x.val - i.val, by omega⟩, Fin.ext (by simp only [botRows]; omega)⟩
      rw [hW.1 i x this, zero_mul]
  have hrow : Matrix.vecMul w G = -fun c => g i (leftCols k (by omega) c) := by
    funext c
    have h0 := invU_mul_eq_zero hτ hV hg hWU i (leftCols k (by omega) c)
      (by simp only [leftCols]; omega)
    rw [hsplit] at h0
    rw [Pi.neg_apply, Matrix.vecMul, dotProduct, eq_neg_iff_add_eq_zero, add_comm]
    exact h0
  have : w = Matrix.vecMul w (G * C) := by rw [hC, Matrix.vecMul_one]
  rw [← Matrix.vecMul_vecMul, hrow] at this
  have h2 := congrFun this r
  simp only [w] at h2
  rw [h2, Matrix.vecMul, dotProduct, ← Finset.sum_neg_distrib]
  simp only [Pi.neg_apply, neg_mul]

end Counting
