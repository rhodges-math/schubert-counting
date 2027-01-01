module

public import SchubertCounting.Paper.CountingSpanRowBraid

/-! # Adjacent swaps acting on an invertible matrix and a tensor -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {n : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- Permutation matrices as units of the square matrix ring. -/
def permMatrixUnit (K : Type*) [DivisionRing K] (n : ℕ) :
    Equiv.Perm (Fin n) →* (Matrix (Fin n) (Fin n) K)ˣ where
  toFun σ := ⟨permBlock σ, permBlock σ⁻¹,
    by rw [permBlock_mul, mul_inv_cancel, permBlock_one],
    by rw [permBlock_mul, inv_mul_cancel, permBlock_one]⟩
  map_one' := Units.ext permBlock_one
  map_mul' σ τ := Units.ext (permBlock_mul σ τ).symm

/-- An adjacent exchange of rows with its tensor translation. -/
noncomputable def rowSwapRun (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) (i : Fin (n - 1))
    (p : (Matrix (Fin n) (Fin n) K)ˣ × (V ⊗[ℚ] V)) :
    (Matrix (Fin n) (Fin n) K)ˣ × (V ⊗[ℚ] V) :=
  (permMatrixUnit K n (adjSwap i) * p.1, p.2 + rowSwapDelta ν ψ p.1.val i)

/-- The lifted exchange is an involution. -/
theorem rowSwapRun_involutive (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) (i : Fin (n - 1)) :
    Function.Involutive (rowSwapRun ν ψ i) := by
  rintro ⟨A, t⟩
  apply Prod.ext
  · apply Units.ext
    change permBlock (adjSwap i) * (permBlock (adjSwap i) * A.val) = A.val
    rw [← Matrix.mul_assoc, permBlock_adjSwap_mul_self, Matrix.one_mul]
  · change t + rowSwapDelta ν ψ A.val i +
      rowSwapDelta ν ψ (permBlock (adjSwap i) * A.val) i = t
    rw [add_assoc, rowSwapDelta_adjSwap_add ν ψ A.isUnit, add_zero]

/-- The lifted adjacent transposition, as a permutation of pairs. -/
noncomputable def rowSwapPerm (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) (i : Fin (n - 1)) :
    Equiv.Perm ((Matrix (Fin n) (Fin n) K)ˣ × (V ⊗[ℚ] V)) :=
  (rowSwapRun_involutive ν ψ i).toPerm (rowSwapRun ν ψ i)

/-- Two occurrences of the same lifted adjacent transposition cancel. -/
theorem rowSwapPerm_mul_self (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) (i : Fin (n - 1)) :
    rowSwapPerm ν ψ i * rowSwapPerm ν ψ i = 1 := by
  ext p : 1
  exact rowSwapRun_involutive ν ψ i p

/-- Disjoint simple transpositions commute after lifting the tensor corrections. -/
theorem rowSwapPerm_mul_comm (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) {i j : Fin (n - 1)}
    (hd : i.val + 1 < j.val ∨ j.val + 1 < i.val) (hc : Commute (adjSwap i) (adjSwap j)) :
    rowSwapPerm ν ψ i * rowSwapPerm ν ψ j = rowSwapPerm ν ψ j * rowSwapPerm ν ψ i := by
  ext p : 1
  obtain ⟨A, t⟩ := p
  apply Prod.ext
  · change permMatrixUnit K n (adjSwap i) * (permMatrixUnit K n (adjSwap j) * A) =
        permMatrixUnit K n (adjSwap j) * (permMatrixUnit K n (adjSwap i) * A)
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hc.eq]
  · change t + rowSwapDelta ν ψ A.val j +
        rowSwapDelta ν ψ (permBlock (adjSwap j) * A.val) i =
      t + rowSwapDelta ν ψ A.val i + rowSwapDelta ν ψ (permBlock (adjSwap i) * A.val) j
    rw [rowSwapDelta_adjSwap_distant ν ψ A.val i j hd,
      rowSwapDelta_adjSwap_distant ν ψ A.val j i (hd.elim Or.inr Or.inl)]
    abel

/-- The lifted simple transpositions satisfy the braid relation. -/
theorem rowSwapPerm_braid (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) {i j : Fin (n - 1)}
    (hij : letterRight i = letterLeft j)
    (h : adjSwap j * adjSwap i * adjSwap j = adjSwap i * adjSwap j * adjSwap i) :
    rowSwapPerm ν ψ j * rowSwapPerm ν ψ i * rowSwapPerm ν ψ j =
      rowSwapPerm ν ψ i * rowSwapPerm ν ψ j * rowSwapPerm ν ψ i := by
  ext p : 1
  obtain ⟨A, t⟩ := p
  apply Prod.ext
  · change permMatrixUnit K n (adjSwap j) *
        (permMatrixUnit K n (adjSwap i) * (permMatrixUnit K n (adjSwap j) * A)) =
      permMatrixUnit K n (adjSwap i) *
        (permMatrixUnit K n (adjSwap j) * (permMatrixUnit K n (adjSwap i) * A))
    simp only [← mul_assoc, ← map_mul, h]
  · change t + rowSwapDelta ν ψ A.val j +
        rowSwapDelta ν ψ (permBlock (adjSwap j) * A.val) i +
          rowSwapDelta ν ψ (permBlock (adjSwap i) * (permBlock (adjSwap j) * A.val)) j =
      t + rowSwapDelta ν ψ A.val i + rowSwapDelta ν ψ (permBlock (adjSwap i) * A.val) j +
        rowSwapDelta ν ψ (permBlock (adjSwap j) * (permBlock (adjSwap i) * A.val)) i
    simpa only [add_assoc] using congrArg (t + ·) (rowSwapDelta_braid ν ψ A.isUnit i j hij)

end Counting
