module

public import SchubertCounting.Paper.CountingPivotReversalSchedule
public import SchubertCounting.Paper.CountingTriangleLatticeDivisionColumnChange

/-! # The exchange tensor on the original row labels -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {D Γ V : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ

/-- The identity-order pivots of an invertible lower triangular matrix are
its diagonal entries. -/
theorem divisionRingPivotValues_lower_diagonal
    (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (A : U)
    (hT : ∀ i j, i < j → A.val i j = 0) (hD : ∀ i, A.val i i ≠ 0) :
    divisionRingOrderedPivotValues ν ψ A 1 = fun i => ψ (val0 ν (A.val i i)) := by
  let d (i : Fin (m + 1)) := A.val i i
  let B : U :=
    ⟨diagonal d, diagonal (fun i => (d i)⁻¹), by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hD i)), by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun i => inv_mul_cancel₀ (hD i))⟩
  let L := A * B⁻¹
  have hL : IsLowerUni L.val := by
    constructor
    · intro i j hij
      change (A.val * diagonal (fun k => (d k)⁻¹)) i j = 0
      rw [mul_diagonal, hT i j hij, zero_mul]
    · intro i
      change (A.val * diagonal (fun k => (d k)⁻¹)) i i = 1
      rw [mul_diagonal, mul_inv_cancel₀ (hD i)]
  have hB : InUpperBorel B.val :=
    ⟨fun i j h => diagonal_apply_ne d h.ne.symm, fun i => by
      change IsUnit (diagonal d i i)
      rw [diagonal_apply_eq]
      exact isUnit_iff_ne_zero.mpr (hD i)⟩
  let F : LowerBruhatForm A := ⟨L, 1, B, hL, hB, by simp only [L, map_one, mul_one,
    mul_assoc, inv_mul_cancel, mul_one]⟩
  rw [F.gaussianValues_one]
  funext i
  change ψ (val0 ν (diagonal d i i)) = _
  rw [diagonal_apply_eq]

/-- Adjacent rows change only their own original labelled pivots and preserve
the sum of those two values. -/
theorem divisionRingOrderedPivotValues_step_pair
    (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (A : U)
    (ρ : Equiv.Perm (Fin (m + 1))) (k : Fin m) :
    let l := ρ (letterLeft (n := m + 1) k)
    let r := ρ (letterRight (n := m + 1) k)
    let a := divisionRingOrderedPivotValues ν ψ A ρ
    let b := divisionRingOrderedPivotValues ν ψ A (ρ * adjSwap (n := m + 1) k)
    (∀ j, j ≠ l → j ≠ r → b j = a j) ∧ b l + b r = a l + a r := by
  intro l r a b
  let B := (permMatrixUnit D (m + 1) ρ)⁻¹ * A
  obtain ⟨F, _⟩ := exists_lowerBruhatForm_gaussian B
  obtain ⟨hFix, -, hAdd⟩ := F.divisionRing_row_exchange_withTop ν ψ k
  have ha (j) : divisionRingOrderedPivotValues ν ψ B 1 j = a (ρ j) := by
    simpa only [mul_one, Function.comp_apply] using
      congrFun (divisionRingOrderedPivotValues_perm_left ν ψ A ρ 1) j
  have hb (j) : divisionRingOrderedPivotValues ν ψ B (adjSwap (n := m + 1) k) j = b (ρ j) :=
    congrFun (divisionRingOrderedPivotValues_perm_left ν ψ A ρ (adjSwap (n := m + 1) k)) j
  refine ⟨?_, ?_⟩
  · intro j hjl hjr
    obtain ⟨j, rfl⟩ := ρ.surjective j
    rw [← ha, ← hb]
    exact hFix j (fun h => hjl (congrArg ρ h)) (fun h => hjr (congrArg ρ h))
  · change b (ρ (letterLeft k)) + b (ρ (letterRight k)) =
      a (ρ (letterLeft k)) + a (ρ (letterRight k))
    rw [← ha, ← ha, ← hb, ← hb]
    exact hAdd

/-- The two increments at a step of the right-to-left reversal. -/
noncomputable def divisionRingReversalIncrements (ν : AddValuation D (WithTop Γ))
    (ψ : Γ →+ V) (A : U) (i : Fin (pivotReversalWord (m + 1)).length) : V × V :=
  let p := pivotReversalRows i
  let a := divisionRingOrderedPivotValues ν ψ A (pivotReversalOrder (m + 1) i.val)
  let b := divisionRingOrderedPivotValues ν ψ A (pivotReversalOrder (m + 1) (i.val + 1))
  (b p.2 - a p.1, b p.2 - a p.2)

/-- Either increment updates the two labelled pivots and recovers the previous
pair. All other labelled pivot values stay fixed. -/
noncomputable def divisionRingReversalExchange (ν : AddValuation D (WithTop Γ))
    (ψ : Γ →+ V) (A : U) (i : Fin (pivotReversalWord (m + 1)).length) :
    PivotExchange (divisionRingOrderedPivotValues ν ψ A (pivotReversalOrder (m + 1) i.val))
      (divisionRingOrderedPivotValues ν ψ A (pivotReversalOrder (m + 1) (i.val + 1)))
      (divisionRingReversalIncrements ν ψ A i).1 (divisionRingReversalIncrements ν ψ A i).2 := by
  let p := pivotReversalRows i
  let a := divisionRingOrderedPivotValues ν ψ A (pivotReversalOrder (m + 1) i.val)
  let b := divisionRingOrderedPivotValues ν ψ A (pivotReversalOrder (m + 1) (i.val + 1))
  have hPair : (∀ j, j ≠ p.1 → j ≠ p.2 → b j = a j) ∧
      b p.1 + b p.2 = a p.1 + a p.2 := by
    dsimp only [a, b, p, pivotReversalRows]
    rw [pivotReversalOrder_succ i]
    exact divisionRingOrderedPivotValues_step_pair ν ψ A _ _
  have hne : p.1 ≠ p.2 := by
    rw [show p = (pivotReversalPairEquiv (m + 1) i).val from (pivotReversalPairEquiv_rows i).symm]
    exact (pivotReversalPairEquiv (m + 1) i).property.ne
  have hLeft : b p.1 = a p.1 + a p.2 - b p.2 := by
    rw [← hPair.2, add_sub_cancel_right]
  change PivotExchange a b (b p.2 - a p.1) (b p.2 - a p.2)
  refine ⟨p.1, p.2, hne, ?_, ?_, ?_, ?_, hPair.1⟩
  · rw [hLeft]; abel
  · abel
  · rw [hLeft]; abel
  · abel

variable [Module ℚ V]

/-- The intrinsic exchange tensor is the sum of the simple tensors of the two
increments at the unique exchange of every pair of original row labels. -/
theorem divisionRingExchangeTensor_eq_sum
    (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (A : U) :
    divisionRingExchangeTensor ν ψ A =
      ∑ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2},
        let a := divisionRingReversalIncrements ν ψ A ((pivotReversalPairEquiv (m + 1)).symm p)
        a.1 ⊗ₜ[ℚ] a.2 := by
  let f (i : Fin (pivotReversalWord (m + 1)).length) :=
    let a := divisionRingReversalIncrements ν ψ A i
    a.1 ⊗ₜ[ℚ] a.2
  change _ = ∑ p, f ((pivotReversalPairEquiv (m + 1)).symm p)
  rw [Equiv.sum_comp (pivotReversalPairEquiv (m + 1)).symm f]
  change divisionRingExchangeTensorAlong ν ψ A (pivotReversalWord (m + 1)) = _
  unfold divisionRingExchangeTensorAlong
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => (divisionRingReversalExchange ν ψ A i).stepCost

/-- The full lower-target tensor consists of the exchange terms and the initial
diagonal pivots. -/
theorem divisionRingTargetTensor_eq_sum
    (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (A : U)
    (hT : ∀ i j, i < j → A.val i j = 0) (hD : ∀ i, A.val i i ≠ 0) :
    let δ := divisionRingOrderedPivotValues ν ψ A 1
    divisionRingExchangeTensor ν ψ A + pivotPairing δ δ =
      (∑ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2},
        let a := divisionRingReversalIncrements ν ψ A ((pivotReversalPairEquiv (m + 1)).symm p)
        a.1 ⊗ₜ[ℚ] a.2) + ∑ i, ψ (val0 ν (A.val i i)) ⊗ₜ[ℚ] ψ (val0 ν (A.val i i)) := by
  intro δ
  refine congrArg₂ (· + ·) (divisionRingExchangeTensor_eq_sum ν ψ A) ?_
  change (∑ i, δ i ⊗ₜ[ℚ] δ i) = _
  rw [show δ = fun i => ψ (val0 ν (A.val i i)) from
    divisionRingPivotValues_lower_diagonal ν ψ A hT hD]

end Counting
