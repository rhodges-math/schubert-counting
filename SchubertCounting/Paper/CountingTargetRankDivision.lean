module

public import SchubertCounting.Paper.CountingTargetBasesDivision
public import SchubertCounting.Paper.CountingTriangleLatticeTargetRank
public import SchubertCounting.Paper.CountingValueLatticeFamilies

/-! # Lemma 4.21 over a valued division ring

For a Monge-generic `g` over a valued division ring the flags `E•` and `g E•` are opposite, the
two lists of tensor factors of `Θ = Θ_ex(g) + ∑ δ_i ⊗ δ_i` in (4.18) are `ℤ`-bases of `Γ₀`, and
`Θ` has rank `N`. The rank follows as in the paper: the two lists are rationally independent
and generate the same lattice, so the matrix of `Θ` in one of them is unimodular.
-/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {D Γ V : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ

/-- **Lemma 4.21.** Let `g ∈ B⁻` be Monge-generic over a valued division ring: lower
triangular, nonzero on and below the diagonal, with entry valuations `ω_p` satisfying the strict
Monge inequalities and independent over `ℚ`. Then `E•` and `g E•` are opposite
(`g ∈ B⁺ P_{w₀} B⁺`). The first factors (the `δ_i` and the `ξ_{ij}`) and the second factors (the
`δ_i` and the `η_{ij}`) pair to `Θ = Θ_ex(g) + ∑ δ_i ⊗ δ_i` (4.18), and each list is a `ℤ`-basis
of `Γ₀ = ∑ ℤ ω_p`. In particular `Θ` has rank `N`. -/
theorem monge_target_rank_division (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (g : U)
    (hZ : ∀ r c, r < c → g.val r c = 0) (hN : ∀ r c, c ≤ r → g.val r c ≠ 0)
    (hM : IsStrictMongeValue (fun e : LowerPos (m + 1) => val0 ν (g.val e.row e.col)))
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (g.val e.row e.col)))) :
    let δ := divisionRingOrderedPivotValues ν ψ g 1
    let Γ₀ := AddSubgroup.closure
      (Set.range fun e : LowerPos (m + 1) => ψ (val0 ν (g.val e.row e.col)))
    let Θ := divisionRingExchangeTensor ν ψ g + pivotPairing δ δ
    InUpperOrbit Fin.revPerm g.val ∧
      Θ = ∑ r, reversalFirstFactors ν ψ g r ⊗ₜ[ℚ] reversalSecondFactors ν ψ g r ∧
      LinearIndependent ℤ (reversalFirstFactors ν ψ g) ∧
      LinearIndependent ℤ (reversalSecondFactors ν ψ g) ∧
      AddSubgroup.closure (Set.range (reversalFirstFactors ν ψ g)) = Γ₀ ∧
      AddSubgroup.closure (Set.range (reversalSecondFactors ν ψ g)) = Γ₀ ∧
      tensorRank Θ = numLower (m + 1) := by
  intro δ Γ₀ Θ
  obtain ⟨-, hOpp, -⟩ := exists_mongeTarget_lift_tensor_rank ν ψ hZ hN hM hi
  obtain ⟨hT, ha, hb, hca, hcb⟩ := monge_target_bases_division ν ψ g hZ hN hM hi
  obtain ⟨e, -⟩ := reversal_recorded_values ν ψ g hZ hN hM
  obtain ⟨C, hdet, hC⟩ := exists_unimodular_pair_matrix ha hb (hca.trans hcb.symm)
  have hrank : tensorRank Θ = numLower (m + 1) := by
    change tensorRank (divisionRingExchangeTensor ν ψ g + pivotPairing δ δ) = _
    rw [hT, hC, tensorRank_rowTensorMatrix_of_det _ ha C fun h => by
      rw [h, abs_zero] at hdet
      exact zero_ne_one hdet]
    exact Fintype.card_congr e
  exact ⟨hOpp, hT, (LinearIndependent.iff_fractionRing ℤ ℚ).mpr ha,
    (LinearIndependent.iff_fractionRing ℤ ℚ).mpr hb, hca, hcb, hrank⟩

end Counting
