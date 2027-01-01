module

public import SchubertCounting.Paper.CountingFixedJoinScalarTensorOutput

/-!
# Blocks of the inverse of an evaluated pencil (Theorem 6.12)

A matrix `P` indexed by `(Fin t × Fin h) × Fin h` consists of `t × t` blocks of size `h²`. For
the `r`th coordinate row `u` and the `c`th coordinate column `v` of `Id_t`, the product
`(u ⊗ Id_{h²}) P (v ⊗ Id_{h²})` is the block `P_{r,c}`, as in the proof of Theorem 6.12.

* `invBlock P r c`: the block `P_{r,c}`.
* `blockMinOrder P r c`: the minimum entry order of `P_{r,c}`.
* `scalarTensorOutput_single`: `(u ⊗ Id) P (v ⊗ Id) = P_{r,c}` for coordinate vectors.
-/

@[expose] public section

namespace Counting.ScalarBlocks

open Matrix SkewFields FixedJoin

noncomputable section

variable {s a b : ℕ}

/-- **The `(r, c)` block** `P_{r,c}` of a matrix of `s × s` blocks, each of size `b a`. -/
def invBlock {R : Type*} (P : Matrix ((Fin s × Fin b) × Fin a) ((Fin s × Fin b) × Fin a) R)
    (r c : Fin s) : Matrix ((Unit × Fin b) × Fin a) ((Unit × Fin b) × Fin a) R :=
  fun x y => P ((r, x.1.2), x.2) ((c, y.1.2), y.2)

/-- **The minimum entry order** `min_{i,j} ord_π([P_{r,c}]_{ij})` of the block `P_{r,c}`. -/
def blockMinOrder {D : Type*} [DivisionRing D]
    (P : Matrix ((Fin s × Fin b) × Fin a) ((Fin s × Fin b) × Fin a) (Laur D)) (r c : Fin s) :
    WithTop ℤ :=
  Finset.univ.inf fun ij : ((Unit × Fin b) × Fin a) × ((Unit × Fin b) × Fin a) =>
    ordL (invBlock P r c ij.1 ij.2)

/-- A ring homomorphism maps a coordinate vector to the coordinate vector. -/
theorem comp_single {K L : Type*} [Field K] [Field L] (φ : K →+* L) (c : Fin s) :
    φ ∘ (Pi.single c 1 : Fin s → K) = Pi.single c 1 := by
  funext i
  by_cases h : i = c
  · subst h
    simp
  · simp [h]

/-- **The coordinate row and column select a block**: for the `r`th coordinate row `u` and the
`c`th coordinate column `v`, `(u ⊗ Id) P (v ⊗ Id) = P_{r,c}`. -/
theorem scalarTensorOutput_single {K : Type*} [Field K]
    (P : Matrix ((Fin s × Fin b) × Fin a) ((Fin s × Fin b) × Fin a) (Laur K)) (r c : Fin s) :
    scalarTensorOutput (Pi.single r 1) (Pi.single c 1) P = invBlock P r c := by
  ext x y
  simp only [scalarTensorOutput, Matrix.mul_apply, rankKronR, replicateRow_apply,
    replicateCol_apply, Function.comp_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    mul_ite, mul_zero, Pi.single_apply]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', invBlock, eq_comm]

end

end Counting.ScalarBlocks
