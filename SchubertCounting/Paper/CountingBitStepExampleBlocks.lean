module

public import SchubertCounting.Paper.CountingBitStepPole

/-! # Example 8.26: the products of the pole example

For `A(𝖦) = π^{2j} 𝖦_1`, `η_r = η_c = π^j` and `V = T_1⁻¹` with row `r = V_{e,·}` and column
`c = V_{·,e}`: `R = π^{-j} r`, `C = π^{-j} c`, hence `η_r R = r`, `C η_c = c`, `C A_1 R = c r`,
and the upper-right block of `f(S)` at the join with `B_1 = P` is `-c r`.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

noncomputable section

variable {D : Type} [DivisionRing D] {K : Type*} [Field K] [Algebra K D] {n : ℕ}

local notation "alg" => algebraMap K (Laur D)

variable (T : Fin 1 → Matrix (Fin n) (Fin n) K) (V : Matrix (Fin n) (Fin n) K)
  (h₁ : T 0 * V = 1) (h₂ : V * T 0 = 1) (e : Fin n)

include h₁ h₂

/-- `R = π^{s-t} r`. -/
theorem pole_rowBlock (t s : ℤ) :
    rowBlock (poleA (D := D) t) T (poleEta s) e =
      Matrix.of fun _ l => piPow (-t + s) * alg (V e l) := by
  refine Matrix.ext fun k l => ?_
  obtain rfl : k = 0 := Subsingleton.elim _ _
  exact poleA_inv_col t s T V h₁ h₂ e l

/-- `C = π^{s-t} c`. -/
theorem pole_colBlock (t s : ℤ) :
    colBlock (poleA (D := D) t) T (poleEta s) e =
      Matrix.of fun l _ => piPow (s + -t) * alg (V l e) := by
  refine Matrix.ext fun l k => ?_
  obtain rfl : k = 0 := Subsingleton.elim _ _
  exact poleA_row_inv t s T V h₁ h₂ l e

/-- `A(T)` is invertible. -/
theorem pole_isUnit (t : ℤ) : IsUnit (tensMat (poleA (D := D) t) (optLetter T)) := by
  have h := poleA_inverse (D := D) t T V h₁ h₂
  rw [poleA_eval] at h ⊢
  refine ⟨⟨piScale t (kmap (T 0)), piScale (-t) (kmap V), ?_, ?_⟩, rfl⟩
  · rw [piScale_mulL, mul_piScaleR, piScale_piScale_add, kmap_mul, h₁, kmap_one, add_neg_cancel,
      piScale_zero_eq]
  · rw [piScale_mulL, mul_piScaleR, piScale_piScale_add, kmap_mul, h₂, kmap_one, neg_add_cancel,
      piScale_zero_eq]

omit h₁ h₂ in
private theorem central_prod (a b c : ℤ) (h : a + b + c = 0) (x y : K) :
    piPow a * alg x * piPow b * (piPow c * alg y) = alg (x * y) := by
  simp only [mul_assoc]
  rw [← mul_assoc (alg x) (piPow b), Algebra.commutes x (piPow b), mul_assoc,
    ← mul_assoc (alg x) (piPow c), Algebra.commutes x (piPow c), mul_assoc,
    ← mul_assoc (piPow b), piPow_mul, ← mul_assoc, piPow_mul, show a + (b + c) = 0 by omega,
    piPow_zero, one_mul, ← map_mul]

/-- **Example 8.26**: `η_r R = r` and `C η_c = c`. -/
theorem pole_eta_products (j : ℤ) :
    (poleEta j ᵥ* rowBlock (poleA (D := D) (2 * j)) T (poleEta j) e = fun l => alg (V e l)) ∧
      (colBlock (poleA (D := D) (2 * j)) T (poleEta j) e *ᵥ poleEta j = fun l => alg (V l e)) := by
  have hf := (pole_example (D := D) j T V h₁ h₂).1
  refine ⟨?_, ?_⟩
  · rw [vecMul_rowBlock]
    funext l
    exact congrFun (congrFun hf e) l
  · rw [colBlock_mulVec]
    funext l
    exact congrFun (congrFun hf l) e

/-- **Example 8.26**: `C A_1 R = c r`. -/
theorem pole_product (j : ℤ) :
    colBlock (poleA (D := D) (2 * j)) T (poleEta j) e * poleA (2 * j) (some 0) *
      rowBlock (poleA (D := D) (2 * j)) T (poleEta j) e =
        Matrix.of fun l l' => alg (V l e * V e l') := by
  rw [pole_colBlock T V h₁ h₂, pole_rowBlock T V h₁ h₂]
  refine Matrix.ext fun l l' => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply, poleA, Finset.univ_unique, Finset.sum_singleton]
  exact central_prod _ _ _ (by ring) _ _

end

end Counting.BitStep
