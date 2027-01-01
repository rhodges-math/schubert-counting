module

public import SchubertCounting.Paper.CountingPerturbThirdFlagRow
public import SchubertCounting.Paper.CountingPerturbCornerTau

/-! # Denominators of the prefix determinants

Over `h × h` blocks of a commutative ring `R`, let `S ⊆ R` be a subring containing the entries
of the target `g = U P_{w₀} τ V` (for us: the polynomials inside the power series), and let
`d_k` be the determinant of the flattened bottom left corner of `g` of size `k`, assumed a unit.
Then, with `W = U⁻¹` and `k_i = n - 1 - i`:

* `d_{k_i} W_{i r}` has entries in `S` (`corner_mul_invU_mem`): the entries to the right of the
  diagonal in row `i` of `U⁻¹` are found by inverting the bottom left corner of size `n - i`, so
  the adjugate formula gives denominators that are corner determinants;
* the same holds for `𝓗 = W X` with `X` having entries in `S` (`corner_mul_reprH_mem`);
* for a set of `ℓ` block rows `I`, `det 𝓗_{I,[ℓ]} · ∏_{i ∈ I} d_{k_i}^h ∈ S`
  (`det_prefix_mul_mem`): the presentation of the prefix fractions with denominators products of
  corner determinants.
-/

@[expose] public section

namespace Counting

open Matrix

variable {R : Type*} [CommRing R] {h n : ℕ}

/-- The flattened determinant of the bottom left corner of size `k`. -/
noncomputable def cornerDet (g : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) (k : ℕ)
    (hk : k ≤ n) : R :=
  (flatBlk (g.submatrix (botRows k hk) (leftCols k hk))).det

/-- The corner determinant used for row `i`: size `n - 1 - i`. -/
noncomputable def rowDen (g : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) (i : Fin n) : R :=
  cornerDet g (n - 1 - i.val) (by omega)

/-- A right inverse of a square of blocks with unit flattened determinant, scaled by that
determinant, has entries in any subring containing the entries of the square. -/
theorem det_mul_unflat_inv_mem (S : Subring R) {k : ℕ}
    (A : Matrix (Fin k) (Fin k) (Matrix (Fin h) (Fin h) R)) (hA : ∀ r c a b, A r c a b ∈ S)
    (hu : IsUnit (flatBlk A).det) (r c : Fin k) (a b : Fin h) :
    (flatBlk A).det * unflatBlk (flatBlk A)⁻¹ r c a b ∈ S := by
  have e : (flatBlk A).det * unflatBlk (flatBlk A)⁻¹ r c a b =
      (flatBlk A).adjugate (a, r) (b, c) := by
    simp only [unflatBlk, Matrix.of_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
  rw [e]
  exact adjugate_mem_subring S _ (fun x y => hA _ _ _ _) _ _

/-- **Corner denominators of the rows of `U⁻¹`**: `d_{n-1-i} W_{i r}` has entries in
`S`. -/
theorem corner_mul_invU_mem (S : Subring R) {U τ V W g : Matrix (Fin n) (Fin n)
    (Matrix (Fin h) (Fin h) R)} (hτ : IsDiagUnit τ) (hV : IsUpperUni V)
    (hg : g = U * permBlock Fin.revPerm * τ * V) (hW : IsUpperUni W) (hWU : W * U = 1)
    (hgS : ∀ r c a b, g r c a b ∈ S) (hd : ∀ k (hk : k ≤ n), IsUnit (cornerDet g k hk))
    (i r : Fin n) (a b : Fin h) : rowDen g i * W i r a b ∈ S := by
  rcases lt_trichotomy r i with hri | rfl | hri
  · rw [hW.1 i r hri, Matrix.zero_apply, mul_zero]
    exact S.zero_mem
  · rw [hW.2 r, Matrix.one_apply]
    split_ifs
    · rw [mul_one]
      exact det_mem_subring S _ fun x y => hgS _ _ _ _
    · rw [mul_zero]
      exact S.zero_mem
  · set k := n - 1 - i.val with hkdef
    have hk : k + i.val + 1 = n := by omega
    set A := g.submatrix (botRows k (by omega)) (leftCols k (by omega))
    have hu : IsUnit (flatBlk A).det := hd k (by omega)
    have hC : A * unflatBlk (flatBlk A)⁻¹ = 1 := by
      apply flatBlk_injective
      rw [flatBlk_mul, flatBlk_unflatBlk, Matrix.mul_nonsing_inv _ hu, flatBlk_one]
    set r' : Fin k := ⟨r.val - (i.val + 1), by omega⟩
    have hr : botRows k (by omega) r' = r := by
      ext
      simp only [botRows, r']
      omega
    have hrow := invU_row hτ hV hg hW hWU i hk hC r'
    rw [hr] at hrow
    rw [hrow, rowDen, cornerDet]
    change (flatBlk A).det * _ ∈ S
    simp only [Matrix.neg_apply, Matrix.sum_apply, Matrix.mul_apply, mul_neg, Finset.mul_sum]
    refine S.neg_mem (S.sum_mem fun c _ => S.sum_mem fun e _ => ?_)
    rw [mul_left_comm]
    exact S.mul_mem (hgS _ _ _ _)
      (det_mul_unflat_inv_mem S A (fun _ _ _ _ => hgS _ _ _ _) hu _ _ _ _)

/-- **Corner denominators of the representative `𝓗 = U⁻¹ X`** of the third flag. -/
theorem corner_mul_reprH_mem (S : Subring R) {U τ V W g : Matrix (Fin n) (Fin n)
    (Matrix (Fin h) (Fin h) R)} (hτ : IsDiagUnit τ) (hV : IsUpperUni V)
    (hg : g = U * permBlock Fin.revPerm * τ * V) (hW : IsUpperUni W) (hWU : W * U = 1)
    (hgS : ∀ r c a b, g r c a b ∈ S) (hd : ∀ k (hk : k ≤ n), IsUnit (cornerDet g k hk))
    (X : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) (hX : ∀ r c a b, X r c a b ∈ S)
    (i c : Fin n) (a b : Fin h) : rowDen g i * (W * X) i c a b ∈ S := by
  simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.mul_sum]
  refine S.sum_mem fun m _ => S.sum_mem fun e _ => ?_
  rw [← mul_assoc]
  exact S.mul_mem (corner_mul_invU_mem S hτ hV hg hW hWU hgS hd i m a e) (hX _ _ _ _)

/-- **The presentation of the prefix fractions**: for `ℓ` block rows `I`, the prefix
determinant of `𝓗 = U⁻¹ X` times `∏_{s} d_{n-1-I_s}^h` lies in `S`. -/
theorem det_prefix_mul_mem (S : Subring R) {U τ V W g : Matrix (Fin n) (Fin n)
    (Matrix (Fin h) (Fin h) R)} (hτ : IsDiagUnit τ) (hV : IsUpperUni V)
    (hg : g = U * permBlock Fin.revPerm * τ * V) (hW : IsUpperUni W) (hWU : W * U = 1)
    (hgS : ∀ r c a b, g r c a b ∈ S) (hd : ∀ k (hk : k ≤ n), IsUnit (cornerDet g k hk))
    (X : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) (hX : ∀ r c a b, X r c a b ∈ S)
    {ℓ : ℕ} (hℓ : ℓ ≤ n) (I : Fin ℓ → Fin n) :
    (flatBlk ((W * X).submatrix I (Fin.castLE hℓ))).det * ∏ s, rowDen g (I s) ^ h ∈ S := by
  set M := flatBlk ((W * X).submatrix I (Fin.castLE hℓ))
  set dv : Fin h × Fin ℓ → R := fun x => rowDen g (I x.2)
  have hprod : ∏ x : Fin h × Fin ℓ, dv x = ∏ s, rowDen g (I s) ^ h := by
    rw [Fintype.prod_prod_type, Finset.prod_comm]
    simp [dv, Finset.prod_const]
  have hdet : (Matrix.diagonal dv * M).det = (∏ s, rowDen g (I s) ^ h) * M.det := by
    rw [Matrix.det_mul, Matrix.det_diagonal, hprod]
  rw [mul_comm, ← hdet]
  refine det_mem_subring S _ fun x y => ?_
  rw [Matrix.diagonal_mul]
  exact corner_mul_reprH_mem S hτ hV hg hW hWU hgS hd X hX _ _ _ _

end Counting
