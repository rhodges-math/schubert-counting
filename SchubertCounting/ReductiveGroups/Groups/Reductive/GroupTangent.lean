module

public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupPoints
public import SchubertCounting.ReductiveGroups.Groups.Reductive.ReductiveTangentRadical
public import SchubertCounting.ReductiveGroups.Groups.Diagonal.MaximalTorusLieCartan
public import SchubertCounting.ReductiveGroups.Groups.Tangents.FiniteTypeAffineGroupDiff

/-!
# Tangent and maximal-torus Lie algebras of a reductive group

These infinitesimal structures precede the choice of a root base or of Weyl
representatives.  Rational representation theory uses only this part.
-/

@[expose] public section

noncomputable section

namespace ReductiveGroups.ReductiveGroupData

open TauCeti LieAlgebra

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] (G : ReductiveGroupData K)

/-- The chosen torus has finite character rank. -/
instance torusIndex_finite : Finite G.torusIndex := G.finiteIndex

/-- The tangent Lie algebra at the identity of the reductive group. -/
abbrev tangent :=
  Derivation K G.coordinateAlgebra (Bialgebra.CounitAlgebra K G.coordinateAlgebra K)

/-- The tangent Lie algebra of a finite type affine group is finite-dimensional. -/
instance tangent_finite : FiniteDimensional K G.tangent :=
  finiteTypeAffineGroup_tangent_finite

/-- The tangent Lie algebra of a reductive group has central solvable radical. -/
instance tangent_hasCentralRadical : LieAlgebra.HasCentralRadical K G.tangent :=
  reductive_tangent_hasCentralRadical G.reductive

/-- The image of the maximal torus tangent in the group tangent algebra. -/
abbrev torusTangent : LieSubalgebra K G.tangent :=
  diagonalizableTangentImage G.torusSplit

/-- The tangent of the maximal torus is a Cartan subalgebra. -/
instance torusTangent_isCartan : G.torusTangent.IsCartanSubalgebra :=
  MaximalTorusLieCartan.maximalTorus_coordinateTangent_isCartan G.torusIdeal
    G.isMaximalTorus G.torusSplit G.split_surjective G.split_eq_zero G.reductive

end ReductiveGroups.ReductiveGroupData
