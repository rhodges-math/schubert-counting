module

public import SchubertCounting.Paper.CountingGenRealValuation
public import SchubertCounting.Paper.CountingGenRealAlg

/-! # The valuation of Proposition 5.31(ii) on `realAlg`

* `realAlg_valuation`: Proposition 5.31(ii) for `D = realAlg k m T`, `T = GVar m σq ρ`, with the
  inclusion `realIota : D → Mat_h(Ω)`.
-/

@[expose] public section

namespace Counting.GenReal

open Matrix CyclicText GaussSeries

noncomputable section

variable (k : Type) [Field k] (m : ℕ) (σq ρ : Type) [Fintype σq] [Fintype ρ]

/-- **Proposition 5.31(ii)** on `realAlg`: there is a valuation `μ` on `D` with
`μ(A) = min_{ij} ν(A_ij)` for every `A ∈ D` whose entries are the images of
`(A_ij) ∈ Mat_h(K(q, Z))`, `ν` the Gauss valuation trivial on `K` with `ν(q_j) = γq_j` and
the entries of `Z_i` of valuation `γZ_i`. -/
theorem realAlg_valuation (γq : σq → ℝ) (γZ : ρ → ℝ) :
    ∃ μ : AddValuation (realAlg k m (GVar m σq ρ)) (WithTop ℝ),
      ∀ (A : realAlg k m (GVar m σq ρ))
        (B : Matrix (Fin (m + 1)) (Fin (m + 1)) (genField k m σq ρ)),
        realIota k m (GVar m σq ρ) A = B.map (realEmb k m σq ρ) →
        μ A = Finset.univ.inf fun ij : Fin (m + 1) × Fin (m + 1) =>
          Counting.weightedGaussFrac zeroConstantValuation
            (gaussCosts (realWeights m σq ρ γq γZ)) (B ij.1 ij.2) := by
  obtain ⟨μ, hμ⟩ := generic_realization_valuation k m σq ρ γq γZ
  exact ⟨μ, fun A B h => hμ A B h⟩

end

end Counting.GenReal
