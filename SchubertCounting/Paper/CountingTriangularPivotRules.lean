module

public import SchubertCounting.Paper.CountingTriangleLatticeGaussianCovariance

/-! # Lemma 4.12: pivot valuations under triangular and permutation factors -/

@[expose] public section

namespace Counting

open Matrix

variable {m : ℕ} {D Γ V : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ

/-- **Lemma 4.12, (4.13a)–(4.13d).** Let `A ∈ GL_n(D)` over a valued division ring, let `L` and
`B` be invertible lower and upper triangular, and let `N` be upper unitriangular. Then
`d_id(L A) = d_id(L) + d_id(A)`, `d_{w₀}(B A) = d_{w₀}(B) + d_{w₀}(A)`, and for all `π, σ`,
`d_σ(P_π⁻¹ A) = P_π⁻¹ d_{πσ}(A)` (the entry at row `i` is that of `d_{πσ}(A)` at `π(i)`) and
`d_π(A N) = d_π(A)`. -/
theorem triangular_pivots (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (A L B N : U)
    (hL : ∀ i j, i < j → L.val i j = 0) (hB : IsUpper B.val) (hN : IsUpperUni N.val) :
    divisionRingOrderedPivotValues ν ψ (L * A) 1 =
        divisionRingOrderedPivotValues ν ψ L 1 + divisionRingOrderedPivotValues ν ψ A 1 ∧
      divisionRingOrderedPivotValues ν ψ (B * A) Fin.revPerm =
        divisionRingOrderedPivotValues ν ψ B Fin.revPerm +
          divisionRingOrderedPivotValues ν ψ A Fin.revPerm ∧
      (∀ π σ : Equiv.Perm (Fin (m + 1)),
        divisionRingOrderedPivotValues ν ψ ((permMatrixUnit D (m + 1) π)⁻¹ * A) σ =
          divisionRingOrderedPivotValues ν ψ A (π * σ) ∘ π) ∧
      ∀ π : Equiv.Perm (Fin (m + 1)),
        divisionRingOrderedPivotValues ν ψ (A * N) π = divisionRingOrderedPivotValues ν ψ A π :=
  ⟨divisionRingOrderedPivotValues_mul_lower ν ψ hL,
    divisionRingPivotValues_rev_mul_upper ν ψ hB,
    fun π σ => divisionRingOrderedPivotValues_perm_left ν ψ A π σ,
    fun π => divisionRingPivotValues_mul_upperUni ν ψ π hN⟩

end Counting
