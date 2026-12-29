import SchubertCounting.ReductiveGroups.Groups.RootCoordinates.BorelRootClosedSubset

/-!
# Borel Root Support Drop

Ordered root products whose nonzero parameters all sit on roots of a
closed set `S` lie in `U_S`: factors with zero parameter are trivial and do
not contribute to any monomial of the logarithm coordinates. -/

noncomputable section
namespace ReductiveGroups

open TauCeti MvPolynomial

universe u
variable {K B ι : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  [CommRing B] [HopfAlgebra K B] [Algebra.FiniteType K B] [Finite ι]

local notation "M" => Multiplicative (ι →₀ ℤ)

private abbrev rootTangentSpace (J : HopfIdeal K B)
    (π : B →ₐc[K] MonoidAlgebra K M)
    (hπ : Function.Surjective π) := (derivationCompLieHom (B := K)
  (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of K B)
    (borelRootUnipotentHopfIdeal J π hπ)).hom).range

omit [IsAlgClosed K] [CharZero K] [Finite ι] in
/-- Closedness applied to a monomial relation whose exponents are supported
on indices with characters in `S`. -/
theorem IsBorelRootCharacterClosed.mem_of_prod_support
    {J : HopfIdeal K B} {π : B →ₐc[K] MonoidAlgebra K M}
    {S : Set (borelRootCharacterIndex J π)} (hS : IsBorelRootCharacterClosed J π S)
    {κ : Type*} (r : κ → borelRootCharacterIndex J π)
    (m : κ →₀ ℕ) (hr : ∀ k ∈ m.support, r k ∈ S) (i : borelRootCharacterIndex J π)
    (h : (m.prod fun k n => (r k).val ^ n) = i.val) : i ∈ S := by
  classical
  apply hS (m.mapDomain r) i
  · intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hj)
    exact hr k hk
  · rw [borelRootCharacter_prod_mapDomain, h]

end ReductiveGroups
