module

public import SchubertCounting.ReductiveGroups.Groups.Representatives.WeylRepReflections
public import SchubertCounting.ReductiveGroups.Groups.Representatives.WeylConjugation

/-! # Multiplication laws for Weyl representatives -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

open TauCeti LieAlgebra LieAlgebra.IsKilling LieModule

universe u
variable {K B ι : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  [CommRing B] [HopfAlgebra K B] [Algebra.FiniteType K B] [Finite ι]

local notation "𝔤" => Derivation K B (Bialgebra.CounitAlgebra K B K)
local notation "M" => Multiplicative (ι →₀ ℤ)

end ReductiveGroups
