module

public import SchubertCounting.Paper.CountingFixedJoinScalarComputed
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The bordered pencil (8.32)

For a pencil `N₀` in the second list and constant matrices `κ_J`, `ρ_I` over `K((π))`, the
bordered pencil `N₃ = [[N₀, κ_J], [ρ_I, 0]]` of (8.32). At any evaluation where `N₀` is
invertible, `N₃` is invertible exactly when the Schur complement `ρ_I N₀⁻¹ κ_J` is, and block
inversion gives `(N₃⁻¹)_{2,1} = (ρ_I N₀⁻¹ κ_J)⁻¹ ρ_I N₀⁻¹` and
`(N₃⁻¹)_{1,2} = N₀⁻¹ κ_J (ρ_I N₀⁻¹ κ_J)⁻¹`. The pencil `N₀ = diag(N₁, N₂)` of Lemma 8.31 is
`diagPencil`.

* `borderUnit`: the explicit inverse of `[[N, κ], [ρ, 0]]` from the Schur complement.
* `borderPencil`, `diagPencil`: the pencils `N₃` of (8.32) and `N₀ = diag(N₁, N₂)`.
* `tensMat_borderPencil`: at a constant tuple the bordered pencil evaluates to the border of the
  evaluation of `N₀`.
-/

@[expose] public section

namespace Counting.OrderMin

open Matrix SkewFields FixedJoin

noncomputable section

section Ring

variable {R : Type*} [Ring R] {n c : Type*} [Fintype n] [DecidableEq n] [Fintype c]
  [DecidableEq c]

/-- **Block inversion for (8.32).** If `N` is invertible and `S = ρ N⁻¹ κ` is invertible, the
bordered matrix `[[N, κ], [ρ, 0]]` is invertible with inverse
`[[N⁻¹ - N⁻¹ κ S⁻¹ ρ N⁻¹, N⁻¹ κ S⁻¹], [S⁻¹ ρ N⁻¹, -S⁻¹]]`. -/
def borderUnit (N : (Matrix n n R)ˣ) (κ : Matrix n c R) (ρ : Matrix c n R)
    (S : (Matrix c c R)ˣ) (hS : S.val = ρ * (N⁻¹).val * κ) :
    (Matrix (n ⊕ c) (n ⊕ c) R)ˣ where
  val := fromBlocks N.val κ ρ 0
  inv := fromBlocks ((N⁻¹).val - (N⁻¹).val * κ * (S⁻¹).val * ρ * (N⁻¹).val)
    ((N⁻¹).val * κ * (S⁻¹).val) ((S⁻¹).val * ρ * (N⁻¹).val) (-(S⁻¹).val)
  val_inv := by
    have h1 : N.val * (N⁻¹).val = 1 := N.mul_inv
    have h2 : S.val * (S⁻¹).val = 1 := S.mul_inv
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · simp only [Matrix.mul_sub, ← Matrix.mul_assoc, h1, Matrix.one_mul, sub_add_cancel]
    · simp only [← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_neg, add_neg_cancel]
    · simp only [Matrix.mul_sub, ← Matrix.mul_assoc, ← hS, h2, Matrix.one_mul, Matrix.zero_mul,
        add_zero, sub_self]
    · simp only [← Matrix.mul_assoc, ← hS, h2, Matrix.zero_mul, add_zero]
  inv_val := by
    have h1 : (N⁻¹).val * N.val = 1 := N.inv_mul
    have h2 : (S⁻¹).val * S.val = 1 := S.inv_mul
    have hS' : S.val = ρ * ((N⁻¹).val * κ) := hS.trans (Matrix.mul_assoc _ _ _)
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · simp only [Matrix.sub_mul, Matrix.mul_assoc, h1, Matrix.mul_one, sub_add_cancel]
    · simp only [Matrix.sub_mul, Matrix.mul_assoc, ← hS', h2, Matrix.mul_one, Matrix.mul_zero,
        add_zero, sub_self]
    · simp only [Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.neg_mul, add_neg_cancel]
    · simp only [Matrix.mul_assoc, ← hS', h2, Matrix.mul_zero, add_zero]

end Ring

section Pencils

variable {E : Type} [Field E] {ι : Type} [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  {n c n₁ n₂ : ℕ}

/-- **(8.32)** The bordered pencil `N₃ = [[N₀, κ_J], [ρ_I, 0]]`: the constant coefficient is
bordered by `κ_J` and `ρ_I`, every other coefficient by zeros. -/
def borderPencil (N₀ : Option ι → Matrix (Fin n) (Fin n) (Laur E))
    (κ : Matrix (Fin n) (Fin c) (Laur E)) (ρ : Matrix (Fin c) (Fin n) (Laur E)) :
    Option ι → Matrix (Fin (n + c)) (Fin (n + c)) (Laur E)
  | none => (fromBlocks (N₀ none) κ ρ 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  | some l => (fromBlocks (N₀ (some l)) 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The block sum `N₀ = diag(N₁, N₂)` of two pencils (Lemma 8.31). -/
def diagPencil (N₁ : Option ι → Matrix (Fin n₁) (Fin n₁) (Laur E))
    (N₂ : Option ι → Matrix (Fin n₂) (Fin n₂) (Laur E)) :
    Option ι → Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) (Laur E) :=
  fun l => (fromBlocks (N₁ l) 0 0 (N₂ l)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The index equivalence moving the border of a constant evaluation outside. -/
def borderIndex (n c q : ℕ) : (Fin n × Fin q) ⊕ (Fin c × Fin q) ≃ Fin (n + c) × Fin q :=
  (Equiv.sumProdDistrib (Fin n) (Fin c) (Fin q)).symm.trans
    (Equiv.prodCongr finSumFinEquiv (Equiv.refl _))

omit [LinearOrder ι] [WellFoundedLT ι] in
/-- **(8.32) at a constant tuple.** At a tuple `H` with `H_0 = 1`, the bordered pencil evaluates
to the border of `N₀(H)` by `κ_J ⊗ Id` and `ρ_I ⊗ Id`. -/
theorem tensMat_borderPencil {q : ℕ} (N₀ : Option ι → Matrix (Fin n) (Fin n) (Laur E))
    (κ : Matrix (Fin n) (Fin c) (Laur E)) (ρ : Matrix (Fin c) (Fin n) (Laur E))
    (H : Option ι → Matrix (Fin q) (Fin q) E) (hH : H none = 1) :
    (tensMat (borderPencil N₀ κ ρ) H).submatrix (borderIndex n c q) (borderIndex n c q) =
      fromBlocks (tensMat N₀ H) (rankKronR κ) (rankKronR ρ) 0 := by
  have h1 (x y : Fin q) : algebraMap E (Laur E) (H none x y) = if x = y then 1 else 0 := by
    rw [hH, Matrix.one_apply]
    split_ifs <;> simp
  ext (⟨a, x⟩ | ⟨a, x⟩) (⟨b, y⟩ | ⟨b, y⟩) <;>
    simp only [tensMat, borderIndex, Fintype.sum_option, borderPencil, Matrix.submatrix_apply,
      Equiv.trans_apply, Equiv.sumProdDistrib_symm_apply_left,
      Equiv.sumProdDistrib_symm_apply_right, Equiv.prodCongr_apply, Prod.map,
      Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, rankKronR, h1, Equiv.refl_apply] <;>
    split_ifs <;> simp

end Pencils

end

end Counting.OrderMin
