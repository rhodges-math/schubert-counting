module

public import SchubertCounting.ReductiveGroups.Lie.Roots.CanonicalRootWeightRealization
public import SchubertCounting.ReductiveGroups.Lie.Exponential.InjectiveAdjointExponential

/-!
# Root Adjoint Exponential

The finite exponential of a root-vector adjoint action in a split Lie algebra. -/

@[expose] public section

noncomputable section

namespace ReductiveGroups

open LieAlgebra LieAlgebra.IsKilling LieModule

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- The exponential of the scaled adjoint derivation of a nonzero root vector. -/
def rootAdjointExponential (χ : H → K) (hχ : χ ≠ 0)
    (x : L) (hx : x ∈ rootSpace H χ) (n : K) : L ≃ₗ⁅K⁆ L :=
  nilpotentLieAdjointExponential x
    (LieAlgebra.isNilpotent_ad_of_mem_rootSpace H hχ hx) (-n)

end ReductiveGroups
