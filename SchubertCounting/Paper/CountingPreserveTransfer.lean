module

public import SchubertCounting.Paper.CountingPreserveAugment

/-! # Normalizing a pencil together with its row and column (proof of Proposition 7.48)

Suppose `f(𝖦)` is integral. Since the augmented pencil keeps the order,
`N(𝖦, Z) = A(𝖦) + Z ⊗ η_c η_r` is invertible, and Lemma 7.45 applied to `N` with the full list
`(𝖦, Z)` gives `P`, `Q` such that `Ã = P A Q` and `η̃_c η̃_r = P η_c η_r Q` are integral and the
reduced pencil of `P N Q` is invertible at `(𝖦, Z)`. The same basis changes shift the determinant
orders of `N` and `A` by the same amount, so `orddet Ã(𝖦) = 0` and `\overline{Ã}(𝖦)` is invertible.
The outputs are unchanged at every evaluation, and after rescaling the column by `π^(-c)` and the
row by `π^c` both are integral (`exists_rescale`).
-/

@[expose] public section

namespace Counting.Preserve

open Matrix Module SkewFields CentralMultivar FixedJoin

noncomputable section

variable {K R R₀ : Type*} [Field K] [DivisionRing R] [Algebra K R] [DivisionRing R₀]
  {m a n s H : ℕ}

section Helpers

variable {S : Type*} [DivisionRing S]

/-- Basis changes of an outer product: `P (u v) Q = (P u) (v Q)`. -/
theorem mul_vecMulVec_mul (P Q : Matrix (Fin a) (Fin a) S) (u v : Fin a → S) :
    P * vecMulVec u v * Q = vecMulVec (P *ᵥ u) (Matrix.vecMul v Q) := by
  refine Matrix.ext fun k l => ?_
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]

/-- The output with zero column vanishes. -/
theorem outMat_zero_col {p : ℕ} (X : Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur S))
    (ηr : Fin a → Laur S) : outMat X ηr 0 = 0 := by
  have h : (repeatCol (0 : Fin a → Laur S) : Matrix (Fin a × Fin p) (Fin p) (Laur S)) = 0 :=
    Matrix.ext fun x y => by simp [repeatCol]
  rw [outMat, h, Matrix.mul_zero]

/-- The output with zero row vanishes. -/
theorem outMat_zero_row {p : ℕ} (X : Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur S))
    (ηc : Fin a → Laur S) : outMat X 0 ηc = 0 := by
  have h : (repeatRow (0 : Fin a → Laur S) : Matrix (Fin p) (Fin a × Fin p) (Laur S)) = 0 :=
    Matrix.ext fun x y => by simp [repeatRow]
  rw [outMat, h, Matrix.zero_mul, Matrix.zero_mul]

/-- If the outer product `γ ρ` is integral and both are nonzero, then rescaling the column by
`π^(-c)` and the row by `π^c`, for `c` the minimum entry order of `γ`, makes both integral. -/
theorem exists_rescale (γ ρ : Fin a → Laur S) (hW : ∀ k l, IsIntL (γ k * ρ l)) :
    γ = 0 ∨ ρ = 0 ∨
      ∃ c : ℤ, (∀ k, IsIntL (piPow (-c) * γ k)) ∧ (∀ k, IsIntL (piPow c * ρ k)) := by
  classical
  by_cases hγ : γ = 0
  · exact Or.inl hγ
  by_cases hρ : ρ = 0
  · exact Or.inr (Or.inl hρ)
  right; right
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hγ
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hρ
  obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun k => γ k ≠ 0)
    (fun k => ordZ (γ k)) ⟨k, by simpa using hk⟩
  obtain ⟨l0, hl0, hminl⟩ := Finset.exists_min_image (Finset.univ.filter fun l => ρ l ≠ 0)
    (fun l => ordZ (ρ l)) ⟨l, by simpa using hl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk0 hl0 hmin hminl
  have hsum : 0 ≤ ordZ (γ k0) + ordZ (ρ l0) := by
    rw [← (ordZ_mul hk0 hl0).1]
    exact (isIntL_iff_ordZ (mul_ne_zero hk0 hl0)).mp (hW k0 l0)
  refine ⟨ordZ (γ k0), fun j => ?_, fun j => ?_⟩
  · by_cases hj : γ j = 0
    · rw [hj, mul_zero]
      exact isIntL_zero
    rw [isIntL_iff_ordZ (mul_ne_zero (piPow_ne_zero' _) hj), (ordZ_mul (piPow_ne_zero' _) hj).1,
      ordZ_piPow]
    have := hmin j hj
    omega
  · by_cases hj : ρ j = 0
    · rw [hj, mul_zero]
      exact isIntL_zero
    rw [isIntL_iff_ordZ (mul_ne_zero (piPow_ne_zero' _) hj), (ordZ_mul (piPow_ne_zero' _) hj).1,
      ordZ_piPow]
    have := hminl j hj
    omega

end Helpers

private theorem mapL_comp_apply {A B C : Type*} [DivisionRing A] [DivisionRing B]
    [DivisionRing C] (f : B →+* C) (g : A →+* B) (x : Laur A) :
    mapL f (mapL g x) = mapL (f.comp g) x :=
  laur_ext fun j => by simp only [coeffL_mapL, RingHom.comp_apply]

private theorem mapL_id_apply' (x : Laur R) : mapL (RingHom.id R) x = x :=
  laur_ext fun j => coeffL_mapL (φ := RingHom.id R) x j

/-- The output at `𝖦`, embedded in `𝔅(𝖦, Z)((π))`, is the output of the pencil with zero
coefficient of `Z`. -/
theorem outMat_snocPencil (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R))
    (hA : IsUnit (genEval A H)) (ηr ηc : Fin a → Laur R) :
    outMat (genEval (snocPencil A 0) H) (mapL foldedFractionConst ∘ ηr)
      (mapL foldedFractionConst ∘ ηc) =
      (outMat (genEval A H) (mapL foldedFractionConst ∘ ηr)
        (mapL foldedFractionConst ∘ ηc)).map (mapL (fracIncl R m H)) := by
  rw [outMat_map _ hA, genEval_snocPencil]
  congr 1 <;> funext k <;> simp only [Function.comp_apply, mapL_comp_apply, fracIncl_comp_const]

/-- Basis changes `P`, `Q` of the coefficients act on evaluations at tuples over `K` by
`Id ⊗ P` and `Id ⊗ Q`. -/
theorem tensMat_change (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R))
    (P Q : Matrix (Fin a) (Fin a) (Laur R)) {p : ℕ} (Y : Fin m → Matrix (Fin p) (Fin p) K) :
    tensMat (fun i => P * A i * Q) (optLetter Y) =
      kronId P * tensMat A (optLetter Y) * kronId Q := by
  rw [tensMat_eq_laur, tensMat_eq_laur, letterTensorLaur_change _ A _ (algebraMap_commute Y) P Q]
  have hP : P.map (mapL (RingHom.id R)) = P := Matrix.ext fun i j => mapL_id_apply' _
  have hQ : Q.map (mapL (RingHom.id R)) = Q := Matrix.ext fun i j => mapL_id_apply' _
  rw [hP, hQ]

end

end Counting.Preserve
