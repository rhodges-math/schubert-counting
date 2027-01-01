module

public import SchubertCounting.ReductiveGroups.Lie.Roots.RootStringNonvanishing
public import SchubertCounting.ReductiveGroups.Roots.Parabolic.ParabolicTripleBondExpression

/-!
# Triple Bond Root Expression Nonvanishing

The Case 2 root expression yields a nonzero iterated Lie bracket
under an explicit additive realization of the abstract root pairing in
the roots of a split semisimple Lie algebra. This does not identify an
arbitrary reductive group's root datum with that Lie algebra. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

open LieAlgebra LieAlgebra.IsKilling LieModule

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced]

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L]

omit [CharZero R] [IsDomain R] [Finite ι] [P.IsCrystallographic]
    [P.IsReduced] [CharZero K] [LieAlgebra.IsKilling K L]
    [FiniteDimensional K L] [IsTriangularizable K H L] in
private theorem realized_weight_of_root_vector_eq
    (Φ : M →+ (H → K)) (ρ : ι → Weight K H L)
    (hρ : ∀ ξ : ι, (ρ ξ : H → K) = Φ (P.root ξ))
    (δ τ q : ι) (j : ℕ)
    (h : P.root δ = P.root τ + (j : ℤ) • P.root q) :
    (ρ δ : H → K) = (ρ τ : H → K) + (j : ℤ) • (ρ q : H → K) := by
  rw [hρ δ, hρ τ, hρ q, h]
  simp only [map_add, map_zsmul]

end ReductiveGroups
