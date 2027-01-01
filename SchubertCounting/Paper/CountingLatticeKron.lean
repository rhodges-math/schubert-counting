module

public import SchubertCounting.Paper.CountingLatticeFlat
public import SchubertCounting.Paper.CountingLatticeSquareChart
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The square system on `ℓ × h` blocks

In the product bounds each coordinate of the square system becomes an `ℓ × h` block: the matrices
on the first factor act on the left (`kronL A = A ⊗ I_h`) and the second chart parameters act on
the right (`kronR B = I_ℓ ⊗ Bᵀ`, so that `kronR B` applied to a block `s` is `s B`). With
`Q = Mat_{ℓ h}(T)`, `X ↦ kronL X` and `y_g ↦ kronR B_g`:
* `state_kron`: the versions from a unit vector are `kronR` of the entries of the products
  `prodSteps B t` of the steps `I - E_{c p}(B_g)` (acting on the right, over `Mat_h(T)`);
* `anchorSq_kron`, `obsFull_kron`: on blocks, `M_J` and `M` have entries
  `X_{r,r'}(α, α') P_{c',c}(β', β)`, the map `S ↦ X S P` on `ℓ × h` blocks.
-/

@[expose] public section

namespace Counting

open Matrix Finset

variable {T : Type*} [CommRing T] {ℓ h : ℕ}

/-- `A ⊗ I_h`: the matrix `A` on the first factor of `ℓ × h` blocks. -/
def kronL (A : Matrix (Fin ℓ) (Fin ℓ) T) : Matrix (Fin ℓ × Fin h) (Fin ℓ × Fin h) T :=
  kroneckerMap (· * ·) A 1

/-- `I_ℓ ⊗ Bᵀ`: right multiplication by `B` on `ℓ × h` blocks. -/
def kronR (B : Matrix (Fin h) (Fin h) T) : Matrix (Fin ℓ × Fin h) (Fin ℓ × Fin h) T :=
  kroneckerMap (· * ·) 1 Bᵀ

/-- The entries of `A ⊗ I_h`. -/
theorem kronL_apply (A : Matrix (Fin ℓ) (Fin ℓ) T) (α α' : Fin ℓ) (β β' : Fin h) :
    kronL A (α, β) (α', β') = A α α' * (1 : Matrix (Fin h) (Fin h) T) β β' := rfl

/-- The entries of `I_ℓ ⊗ Bᵀ`. -/
theorem kronR_apply (B : Matrix (Fin h) (Fin h) T) (α α' : Fin ℓ) (β β' : Fin h) :
    kronR B (α, β) (α', β') = (1 : Matrix (Fin ℓ) (Fin ℓ) T) α α' * B β' β := rfl

/-- `kronR` reverses products. -/
theorem kronR_mul (A B : Matrix (Fin h) (Fin h) T) :
    kronR (ℓ := ℓ) (A * B) = kronR B * kronR A := by
  rw [kronR, kronR, kronR, transpose_mul, ← mul_kronecker_mul, Matrix.one_mul]

/-- `kronR 1 = 1`. -/
theorem kronR_one : kronR (ℓ := ℓ) (1 : Matrix (Fin h) (Fin h) T) = 1 := by
  rw [kronR, transpose_one, one_kronecker_one]

/-- `kronR` is additive: it takes differences to differences. -/
theorem kronR_sub (A B : Matrix (Fin h) (Fin h) T) :
    kronR (ℓ := ℓ) (A - B) = kronR A - kronR B := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kronR_apply, Matrix.sub_apply]
  ring

/-- `kronR 0 = 0`. -/
theorem kronR_zero : kronR (ℓ := ℓ) (0 : Matrix (Fin h) (Fin h) T) = 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [kronR_apply]

/-- `(A ⊗ I)(I ⊗ Bᵀ) = A ⊗ Bᵀ`. -/
theorem kronL_mul_kronR_apply (A : Matrix (Fin ℓ) (Fin ℓ) T) (B : Matrix (Fin h) (Fin h) T)
    (α α' : Fin ℓ) (β β' : Fin h) :
    (kronL (h := h) A * kronR (ℓ := ℓ) B : Matrix (Fin ℓ × Fin h) (Fin ℓ × Fin h) T) (α, β)
      (α', β') = A α α' * B β' β := by
  rw [kronL, kronR, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rfl

namespace ColSystem

variable {n G : ℕ} (C : ColSystem n G)

/-- **The versions on blocks**: from the unit vector at `w'`, the entry `i` of column `j` after
`t` steps is `kronR (P_t)_{col w', j}` at the row of `w'`, where `P_t` is the product of the first
`t` steps `I - E_{c p}(B_g)` over `Mat_h(T)`. -/
theorem state_kron (B : Fin G → Matrix (Fin h) (Fin h) T) (w' : C.InitIdx) (t : ℕ)
    (j i : Fin n) :
    C.state (fun g => kronR (ℓ := ℓ) (B g)) (Pi.single w' 1) t j i =
      if i = w'.1.2 then kronR (C.prodSteps B t w'.1.1 j) else 0 := by
  classical
  induction t generalizing j with
  | zero =>
    rcases w' with ⟨⟨j0, i0⟩, hw⟩
    simp only [state, prodSteps]
    by_cases hi : i = i0 <;> by_cases hj : j = j0
    · subst hi hj
      simp [hw, kronR_one]
    · have : ¬ (j0 = j) := fun e => hj e.symm
      split_ifs <;> simp_all [kronR_zero]
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all
  | succ t ih =>
    simp only [state, prodSteps]
    split_ifs with h1 h2 h3 h3 h3
    · rw [ih, ih, ite_eq_left h3, ite_eq_left h3, mul_shear_apply, ite_eq_left h2, ← kronR_mul,
        ← kronR_sub]
      congr 1
      noncomm_ring
    · rw [ih, ih, ite_eq_right h3, ite_eq_right h3, mul_zero, sub_zero]
    · rw [ih, ite_eq_left h3, mul_shear_apply, ite_eq_right h2, add_zero]
    · rw [ih, ite_eq_right h3]
    · rw [ih, ite_eq_left h3]
    · rw [ih, ite_eq_right h3]

variable (X : Matrix (Fin n) (Fin n) (Matrix (Fin ℓ) (Fin ℓ) T))
  (B : Fin G → Matrix (Fin h) (Fin h) T)

/-- The anchor rows on blocks: `kronL X_{jr w, row w'} kronR P_{col w', jc w}`. -/
theorem anchorSq_kron (jr jc : C.InitIdx → Fin n) (w w' : C.InitIdx) :
    C.anchorSq (X.map kronL) (fun g => kronR (B g)) jr jc w w' =
      kronL (h := h) (X (jr w) w'.1.2) * kronR (C.prodSteps B G w'.1.1 (jc w)) := by
  classical
  simp only [anchorSq, state_kron, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Matrix.map_apply]

/-- The observations on blocks: `kronL X_{er e, row w'} kronR P_{col w', ec e}`. -/
theorem obsFull_kron {κ : Type*} (er ec : κ → Fin n) (e : κ) (w' : C.InitIdx) :
    C.obsFull (X.map kronL) (fun g => kronR (B g)) er ec e w' =
      kronL (h := h) (X (er e) w'.1.2) * kronR (C.prodSteps B G w'.1.1 (ec e)) := by
  classical
  simp only [obsFull, state_kron, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Matrix.map_apply]

end ColSystem

end Counting
