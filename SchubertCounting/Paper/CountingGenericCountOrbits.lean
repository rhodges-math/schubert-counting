module

public import SchubertCounting.Paper.CountingGenericCharts

/-!
# Lower triangular matrices and the orbits of (2.7)

Matrix facts used to identify the points of (2.9) with the solutions of (2.7), over a field:
* a lower triangular `M` with nonzero diagonal gives `M P_z b ∈ B⁻ P_z B⁺`
  (`inLowerOrbit_of_lower`);
* `P_{w₀} b P_{w₀}` is lower triangular for upper `b` (`isLower_rev_conj`);
* a lower triangular matrix with nonzero diagonal has a lower triangular two-sided inverse
  (`exists_lower_inv_of_diag`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

/-- `P_{w₀} b P_{w₀}` is lower triangular, with the reversed diagonal, for upper `b`. -/
theorem isLower_rev_conj {b : Matrix (Fin n) (Fin n) K} (hb : IsUpper b) :
    (∀ r c : Fin n, r < c →
      (permBlock Fin.revPerm * b * permBlock Fin.revPerm : Matrix (Fin n) (Fin n) K) r c = 0) ∧
      ∀ k : Fin n, (permBlock Fin.revPerm * b * permBlock Fin.revPerm :
        Matrix (Fin n) (Fin n) K) k k = b k.rev k.rev := by
  refine ⟨fun r c hrc => ?_, fun k => ?_⟩
  · rw [permBlock_mul_mul_permBlock_apply]
    exact hb _ _ (by simpa [Fin.rev_lt_rev] using hrc)
  · rw [permBlock_mul_mul_permBlock_apply]; simp

/-- `P_{w₀} M P_{w₀}` is upper triangular, with the reversed diagonal, for lower `M`. -/
theorem isUpper_rev_conj {M : Matrix (Fin n) (Fin n) K} (hM : ∀ r c : Fin n, r < c → M r c = 0) :
    IsUpper (permBlock Fin.revPerm * M * permBlock Fin.revPerm : Matrix (Fin n) (Fin n) K) ∧
      ∀ k : Fin n, (permBlock Fin.revPerm * M * permBlock Fin.revPerm :
        Matrix (Fin n) (Fin n) K) k k = M k.rev k.rev := by
  refine ⟨fun r c hcr => ?_, fun k => ?_⟩
  · rw [permBlock_mul_mul_permBlock_apply]
    exact hM _ _ (by simpa [Fin.rev_lt_rev] using hcr)
  · rw [permBlock_mul_mul_permBlock_apply]; simp

/-- **`M P_z b ∈ B⁻ P_z B⁺`** for `M` lower triangular with nonzero diagonal and `b ∈ B⁺`. -/
theorem inLowerOrbit_of_lower {M b : Matrix (Fin n) (Fin n) K}
    (hM : ∀ r c : Fin n, r < c → M r c = 0) (hd : ∀ k, M k k ≠ 0) (z : Equiv.Perm (Fin n))
    (hb : InUpperBorel b) : InLowerOrbit z (M * permBlock z * b) := by
  set D : Matrix (Fin n) (Fin n) K := diagonal fun k => M k k
  set X := M * diagonal fun k => (M k k)⁻¹
  set D' : Matrix (Fin n) (Fin n) K := diagonal fun k => M (z k) (z k)
  have hX : IsLowerUni X := by
    refine ⟨fun r c hrc => ?_, fun k => ?_⟩
    · simp [X, Matrix.mul_diagonal, hM r c hrc]
    · simp [X, Matrix.mul_diagonal, hd k]
  have hXD : X * D = M := by
    simp only [X, D, Matrix.mul_assoc, diagonal_mul_diagonal]
    rw [show (fun k => (M k k)⁻¹ * M k k) = fun _ => (1 : K) from
      funext fun k => inv_mul_cancel₀ (hd k), diagonal_one, Matrix.mul_one]
  have hDP : D * permBlock z = permBlock z * D' := by
    ext r c
    rw [mul_permBlock_apply, permBlock_mul_apply]
    simp only [D, D', diagonal_apply]
    by_cases h : r = z c
    · subst h; simp
    · have h' : ¬ z.symm r = c := fun h' => h (by rw [← h', Equiv.apply_symm_apply])
      simp [h, h']
  have hD' : InUpperBorel D' :=
    ⟨fun r c h => diagonal_apply_ne _ h.ne', fun k => by simp [D', hd (z k)]⟩
  refine ⟨X, D' * b, hX, hD'.mul hb, ?_⟩
  rw [← hXD, Matrix.mul_assoc X D, hDP]
  simp only [Matrix.mul_assoc]

/-- **A lower triangular matrix with nonzero diagonal has a lower triangular inverse**, again
with nonzero diagonal. -/
theorem exists_lower_inv_of_diag {M : Matrix (Fin n) (Fin n) K}
    (hM : ∀ r c : Fin n, r < c → M r c = 0) (hd : ∀ k, M k k ≠ 0) :
    ∃ Mi : Matrix (Fin n) (Fin n) K, (∀ r c : Fin n, r < c → Mi r c = 0) ∧ (∀ k, Mi k k ≠ 0) ∧
      Mi * M = 1 ∧ M * Mi = 1 := by
  set P : Matrix (Fin n) (Fin n) K := permBlock Fin.revPerm
  have hPP : P * P = 1 := permBlock_rev_mul_self
  have hU := isUpper_rev_conj hM
  have hB : InUpperBorel (P * M * P) :=
    ⟨hU.1, fun k => by rw [hU.2 k]; exact isUnit_iff_ne_zero.2 (hd _)⟩
  obtain ⟨Z, hZ, h1, h2⟩ := hB.exists_inv
  have hL := isLower_rev_conj hZ.1
  refine ⟨P * Z * P, hL.1, fun k => by rw [hL.2 k]; exact (hZ.2 _).ne_zero, ?_, ?_⟩
  · calc P * Z * P * M = P * (Z * (P * M * P)) * P := by
          simp only [Matrix.mul_assoc, hPP, Matrix.mul_one]
      _ = 1 := by rw [h1, Matrix.mul_one, hPP]
  · calc M * (P * Z * P) = P * ((P * M * P) * Z) * P := by
          simp only [← Matrix.mul_assoc, hPP, Matrix.one_mul]
      _ = 1 := by rw [h2, Matrix.mul_one, hPP]

end Counting
