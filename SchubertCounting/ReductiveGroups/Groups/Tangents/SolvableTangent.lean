module

public import SchubertCounting.ReductiveGroups.Groups.Solvable.DerivedGroupWordIdentity
public import SchubertCounting.ReductiveGroups.Groups.Solvable.DerivedGroupWordInfinitesimal
public import SchubertCounting.ReductiveGroups.Groups.Solvable.DerivedWordSolvability
public import SchubertCounting.ReductiveGroups.Groups.Tangents.InfinitesimalTangentDetection

/-!
# Solvable Tangent

Solvability of rational points implies solvability of the
tangent Lie algebra of a reduced affine group of finite type. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups
open WithConv

universe u
variable {K B : Type u} [Field K] [IsAlgClosed K]
  [CommRing B] [HopfAlgebra K B] [Algebra.FiniteType K B] [IsReduced B]

/-- Differentiate a balanced group identity using independent leaf
parameters and extract its full mixed coefficient. -/
theorem DerivedLieWord.eq_zero_of_rational_word_identity
    (n : ℕ)
    (h : ∀ x : DerivedWordIndex n → WithConv (B →ₐ[K] K),
      derivedGroupWord n x = 1)
    (d : DerivedWordIndex n → Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K)) :
    derivedLieWord n d = 0 := by
  apply InfinitesimalTangentDetection.eq_zero_of_fullParameter_point_eq_one n
  rw [← derivedInfinitesimalGroupWord_eq_tangent]
  exact derivedGroupWord_eq_one_of_rational n h _

/-- The tangent Lie algebra of a reduced finite-type affine group
with solvable rational points is solvable. -/
theorem SolvableTangent.isSolvable_of_rational_points_isSolvable
    [Group.IsSolvable (WithConv (B →ₐ[K] K))] :
    LieAlgebra.IsSolvable
      (Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K)) := by
  obtain ⟨n, hn⟩ :=
    DerivedWordSolvability.exists_identity_of_isSolvable (G := WithConv (B →ₐ[K] K))
  exact lie_isSolvable_of_derivedLieWord_eq_zero n
    (DerivedLieWord.eq_zero_of_rational_word_identity n hn)

end ReductiveGroups
