module

public import SchubertCounting.ReductiveGroups.Groups.Diagonal.DiagonalizableTorsionTorus

/-!
# Diagonalizable Torus Factor

Every Hopf morphism from a finite-type diagonalizable group to a
torus factors through its canonical torsion-free torus subgroup. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

universe u v
variable {K M : Type u} {L : Type v} [Field K] [CommGroup M] [CommGroup L]
  [IsMulTorsionFree L]

/-- Factor a bialgebra morphism to a torsion-free diagonalizable
coordinate algebra through the universal torsion quotient. -/
def diagonalizableTorusCoordinateFactor
    (π : MonoidAlgebra K M →ₐc[K] MonoidAlgebra K L) :
    MonoidAlgebra K (M ⧸ CommGroup.torsion M) →ₐc[K] MonoidAlgebra K L :=
  MonoidAlgebra.mapDomainBialgHom K
    (torsionFreeFactor (MonoidAlgebra.mapDomainOfBialgHom π))

/-- The equality is

```lean
(diagonalizableTorusCoordinateFactor π).comp torsionFreeCoordinateMap = π
```
-/
theorem diagonalizableTorusCoordinateFactor_comp
    (π : MonoidAlgebra K M →ₐc[K] MonoidAlgebra K L) :
    (diagonalizableTorusCoordinateFactor π).comp torsionFreeCoordinateMap = π := by
  change (MonoidAlgebra.mapDomainBialgHom K
    (torsionFreeFactor (MonoidAlgebra.mapDomainOfBialgHom π))).comp
      torsionFreeCoordinateMap = π
  rw [← mapDomainBialgHom_factor_torsionFree,
    MonoidAlgebra.mapDomainBialgHom_mapDomainOfBialgHom]

/-- The torus's defining ideal contains the canonical torus ideal,
so its closed subgroup lies inside the canonical torus of `D(M)`. -/
theorem torsionFreeTorusIdeal_le_ker
    (π : MonoidAlgebra K M →ₐc[K] MonoidAlgebra K L) :
    (torsionFreeTorusIdeal (K := K) (M := M)).toIdeal ≤
      RingHom.ker (π : MonoidAlgebra K M →+* MonoidAlgebra K L) := by
  intro a ha
  have hq : torsionFreeCoordinateMap (K := K) (M := M) a = 0 := by
    exact (TauCeti.HopfIdeal.mem_kerOfSurjective _ _).mp ha
  apply RingHom.mem_ker.mpr
  have h := congrArg (fun f : MonoidAlgebra K M →ₐc[K] MonoidAlgebra K L => f a)
    (diagonalizableTorusCoordinateFactor_comp π)
  change diagonalizableTorusCoordinateFactor π (torsionFreeCoordinateMap a) = π a at h
  rw [hq, map_zero] at h
  change π a = 0
  exact h.symm

end ReductiveGroups
