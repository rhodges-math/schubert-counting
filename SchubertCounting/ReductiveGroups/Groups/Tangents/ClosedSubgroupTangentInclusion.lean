module

public import SchubertCounting.ReductiveGroups.Groups.Tangents.ClosedSubgroupInterTangent
public import SchubertCounting.ReductiveGroups.Groups.Diagonal.MaximalTorusLieCartan
public import SchubertCounting.ReductiveGroups.Lie.Cartan.CartanQuotient

/-!
# Closed Subgroup Tangent Inclusion

Subgroup containment preserves tangent containment. In
particular, a subgroup containing the fixed maximal torus contains the
center of the reductive tangent Lie algebra. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

universe u
variable {K B : Type u} [Field K] [CommRing B] [HopfAlgebra K B]

/-- Inclusion of closed subgroups reverses inclusion of their defining
ideals, and preserves inclusion of the quotient tangent images. -/
theorem hopfQuotient_tangentImage_antitone
    (I J : TauCeti.HopfIdeal K B) (hJI : J ≤ I) :
    (TauCeti.derivationCompLieHom (B := K)
      (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of K B) I).hom).range ≤
    (TauCeti.derivationCompLieHom (B := K)
      (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of K B) J).hom).range := by
  intro d hd
  apply (tangent_mem_hopfQuotient_iff J d).mpr
  intro b hb
  exact (tangent_mem_hopfQuotient_iff I d).mp hd b (hJI hb)

end ReductiveGroups
