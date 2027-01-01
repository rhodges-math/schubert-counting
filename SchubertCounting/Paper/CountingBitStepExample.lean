module

public import SchubertCounting.Paper.CountingBitStepExampleBlocks

/-! # Example 8.26: a singular congruence that still determines the answer

For `A(𝖦) = π^{2j} 𝖦_1`, `η_r = η_c = π^j` with `j ≥ k`, the data `A_1, η_r, η_c` vanish modulo
`π^k`. With `A' = π A` and `b = 1`, the congruence (8.24) at `T` is
`(π T_1 ⊗ c r) x̃ ≡ π (Id ⊗ c) (mod π^k)`; multiplying by `T_1⁻¹ ⊗ θ` with `θ c = 1` shows that
every integral solution gives `π (Id ⊗ r) x̃ ≡ π T_1⁻¹ = π^2 f'(T) (mod π^k)`, so the new minimum
entry order is `-1`.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

noncomputable section

variable {D : Type} [DivisionRing D] {K : Type*} [Field K] [Algebra K D] {n : ℕ}

local notation "alg" => algebraMap K (Laur D)

section Shapes

variable {a p : ℕ}

/-- `(Id_p ⊗ C)(Id_p ⊗ v) = Id_p ⊗ (C v)`. -/
theorem copyDiag_mul_repeatCol (C : Matrix (Fin n) (Fin a) (Laur D)) (v : Fin a → Laur D) :
    (copyDiag C * repeatCol v : Matrix (Fin n × Fin p) (Fin p) (Laur D)) =
      Matrix.of fun q d => if q.2 = d then (C *ᵥ v) q.1 else 0 := by
  refine Matrix.ext fun ⟨l, c⟩ d => ?_
  by_cases h : c = d
  · subst h
    simp [copyDiag, repeatCol, Matrix.mul_apply, Fintype.sum_prod_type, mulVec, dotProduct]
  · simp [copyDiag, repeatCol, Matrix.mul_apply, Fintype.sum_prod_type, h]

/-- `(Id_p ⊗ v)(Id_p ⊗ R) = Id_p ⊗ (v R)`. -/
theorem repeatRow_mul_copyDiag (v : Fin a → Laur D) (R : Matrix (Fin a) (Fin n) (Laur D)) :
    (repeatRow v * copyDiag R : Matrix (Fin p) (Fin n × Fin p) (Laur D)) =
      Matrix.of fun c q => if c = q.2 then (v ᵥ* R) q.1 else 0 := by
  refine Matrix.ext fun c ⟨l, d⟩ => ?_
  by_cases h : c = d
  · subst h
    simp [copyDiag, repeatRow, Matrix.mul_apply, Fintype.sum_prod_type, vecMul, dotProduct]
  · simp [copyDiag, repeatRow, Matrix.mul_apply, Fintype.sum_prod_type, h]

end Shapes

/-- Increasing the exponent of `𝖦_1` by one: `A' = π A`. -/
theorem bitPencil_poleA (ε : Option (Fin 1) → Bool) (hε : ε (some 0) = true) (t : ℤ) :
    bitPencil ε (poleA (D := D) t) = poleA (t + 1) := by
  funext i
  cases i with
  | none => exact Matrix.ext fun _ _ => mul_zero _
  | some i =>
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine Matrix.ext fun _ _ => ?_
    simp only [bitPencil, poleA, hε, Bool.toNat_true, piScale, Matrix.of_apply, piPow_mul]
    rw [add_comm]
    rfl

variable (T : Fin 1 → Matrix (Fin n) (Fin n) K) (V : Matrix (Fin n) (Fin n) K)
  (h₁ : T 0 * V = 1) (h₂ : V * T 0 = 1) (e : Fin n)

/-- The matrix `c r` over `K`. -/
def crMat : Matrix (Fin n) (Fin n) K := Matrix.of fun l l' => V l e * V e l'

include h₁ h₂

/-- **Example 8.26**, the simplified congruence: the coefficient matrix of (8.24) at `T` is
`π T_1 ⊗ c r`, the right-hand side is `π (Id ⊗ c)` and the multiplier of (8.25) is
`π (Id ⊗ r)`. -/
theorem pole_congruence (j : ℤ) (ε : Option (Fin 1) → Bool) (hε : ε (some 0) = true) :
    bitSystem ε (poleA (D := D) (2 * j)) T T (poleEta j) (poleEta j) e =
        piScale 1 ((Matrix.kroneckerMap (· * ·) (crMat V e) (T 0)).map alg) ∧
      (bitRhs 1 (poleA (D := D) (2 * j)) T (poleEta j) (poleEta j) e : Matrix (Fin n × Fin n) _ _) =
        piScale 1 (Matrix.of fun q d => if q.2 = d then alg (V q.1 e) else 0) ∧
      (bitReadout 1 (poleA (D := D) (2 * j)) T (poleEta j) (poleEta j) e : Matrix (Fin n) _ _) =
        piScale 1 (Matrix.of fun c q => if c = q.2 then alg (V e q.1) else 0) := by
  obtain ⟨hR, hC⟩ := pole_eta_products (D := D) T V h₁ h₂ e j
  refine ⟨?_, ?_, ?_⟩
  · rw [bitSystem, coefficient_eq]
    refine Matrix.ext fun ⟨l, c⟩ ⟨l', d⟩ => ?_
    have hp := pole_product (D := D) T V h₁ h₂ e j
    simp only [rectTensor, Matrix.of_apply, Fintype.sum_option, Fin.sum_univ_one, hp]
    simp [poleA, piScale, optLetter, hε, crMat, Matrix.kroneckerMap_apply, mul_assoc]
  · rw [bitRhs, copyDiag_mul_repeatCol, hC]
    refine Matrix.ext fun q d => ?_
    simp only [piScale, Matrix.of_apply, Nat.cast_one]
  · rw [bitReadout, repeatRow_mul_copyDiag, hR]
    refine Matrix.ext fun c q => ?_
    simp only [piScale, Matrix.of_apply, Nat.cast_one]

/-- **Example 8.26**: `π^2 f'(T) = π T_1⁻¹`. -/
theorem pole_new_output (j : ℤ) (ε : Option (Fin 1) → Bool) (hε : ε (some 0) = true) :
    tupOut (bitPencil ε (poleA (D := D) (2 * j))) T (poleEta j) (poleEta j) =
        piScale (-1) (V.map alg) ∧
      piScale (2 * (1 : ℕ) : ℤ) (tupOut (bitPencil ε (poleA (D := D) (2 * j))) T (poleEta j)
        (poleEta j)) = piScale 1 (V.map alg) := by
  have h : tupOut (bitPencil ε (poleA (D := D) (2 * j))) T (poleEta j) (poleEta j) =
      piScale (-1) (V.map alg) := by
    rw [bitPencil_poleA ε hε, poleA_output _ _ T V h₁ h₂]
    congr 1
    ring
  refine ⟨h, ?_⟩
  rw [h, piScale_piScale_add]
  rfl

end

end Counting.BitStep
