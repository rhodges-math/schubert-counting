module

public import SchubertCounting.Paper.CountingSpanPermAction
public import SchubertCounting.Paper.CountingSpanUpperAction

/-! # The permutation lift translates the tensor coordinate -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA
open scoped TensorProduct

variable {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- The translation contributed by the permutation at a fixed matrix. -/
noncomputable def rowPermutationDelta (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) :
    V ⊗[ℚ] V := (rowPermutationLift ν ψ m σ (A, 0)).2

/-- The group lift permutes the rows and adds a tensor independently of its old value. -/
theorem rowPermutationLift_apply (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) (t : V ⊗[ℚ] V) :
    rowPermutationLift ν ψ m σ (A, t) =
      (permMatrixUnit K (m + 1) σ * A, t + rowPermutationDelta ν ψ σ A) := by
  revert A t
  refine (coxeterSystem m).simple_induction_left
    (p := fun w => ∀ (B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) (x : V ⊗[ℚ] V),
      rowPermutationLift ν ψ m w (B, x) =
        (permMatrixUnit K (m + 1) w * B, x + rowPermutationDelta ν ψ w B)) σ ?_ ?_
  · intro A t
    simp [rowPermutationDelta]
  · intro w i ih A t
    have h : (coxeterSystem m).simple i = adjSwap (n := m + 1) i := coxeterSystem_simple m i
    unfold rowPermutationDelta
    rw [h, map_mul, Equiv.Perm.mul_apply, ih A t, map_mul, Equiv.Perm.mul_apply, ih A 0,
      rowPermutationLift_adjSwap, zero_add]
    apply Prod.ext
    · change permMatrixUnit K (m + 1) (adjSwap i) * (permMatrixUnit K (m + 1) w * A) =
        (permMatrixUnit K (m + 1) (adjSwap i) * permMatrixUnit K (m + 1) w) * A
      rw [mul_assoc]
    · change (t + rowPermutationDelta ν ψ w A) +
        rowSwapDelta ν ψ (permMatrixUnit K (m + 1) w * A).val i =
          t + (rowPermutationDelta ν ψ w A +
            rowSwapDelta ν ψ (permMatrixUnit K (m + 1) w * A).val i)
      rw [add_assoc]

/-- Permutation lifts commute with a fixed tensor translation. -/
theorem rowPermutationLift_commute_translation (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (x : V ⊗[ℚ] V) :
    Commute (rowPermutationLift ν ψ m σ) (rowTensorTranslation x) := by
  show rowPermutationLift ν ψ m σ * rowTensorTranslation x =
    rowTensorTranslation x * rowPermutationLift ν ψ m σ
  ext p : 1
  obtain ⟨A, t⟩ := p
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  change rowPermutationLift ν ψ m σ (1 * A, t + x) =
    (1 * (rowPermutationLift ν ψ m σ (A, t)).1, (rowPermutationLift ν ψ m σ (A, t)).2 + x)
  simp only [one_mul, rowPermutationLift_apply]
  congr 1
  abel

end Counting
