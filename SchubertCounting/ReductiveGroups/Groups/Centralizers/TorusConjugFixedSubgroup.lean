module

public import SchubertCounting.ReductiveGroups.Groups.Hopf.HopfAutomorphismFixedSubgroup
public import SchubertCounting.ReductiveGroups.Groups.Representations.AffineConjugMorphism
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic

/-!
# Torus Conjugation Fixed Subgroup

The fixed subgroup for conjugation by the original torus's field points. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

open TauCeti WithConv

variable {K B M : Type*} [Field K] [CommRing B] [HopfAlgebra K B]
  [CommGroup M]

private theorem torusPoints_mul_comm
    {A : Type*} [CommRing A] [Algebra K A]
    (x y : WithConv (MonoidAlgebra K M →ₐ[K] A)) : x * y = y * x := by
  apply (TauCeti.DiagonalizableGroup.pointsMulEquiv
    (R := K) (A := A) (G := M)).injective
  simp only [map_mul]
  exact mul_comm
    (TauCeti.DiagonalizableGroup.pointsMulEquiv (R := K) (A := A) (G := M) x)
    (TauCeti.DiagonalizableGroup.pointsMulEquiv (R := K) (A := A) (G := M) y)

/-- The original coordinate ideal fixed under conjugation by each
`K`-point of the torus quotient. -/
def torusConjugationFixedHopfIdeal
    (π : B →ₐc[K] MonoidAlgebra K M) : HopfIdeal K B :=
  hopfAutomorphismFixedHopfIdeal (fun g : WithConv (MonoidAlgebra K M →ₐ[K] K) =>
    affineGroupConjugationBialgEquiv (BialgHom.mapDomain π g))

/-- Over every value algebra, fixedness is exactly commutation with the
scalar extensions of all original torus `K`-points. -/
theorem mem_torusConjugationFixed_iff
    (π : B →ₐc[K] MonoidAlgebra K M)
    {A : Type*} [CommRing A] [Algebra K A]
    (x : WithConv (B →ₐ[K] A)) :
    x ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (CommHopfAlgCat.of K B) (torusConjugationFixedHopfIdeal π)
      (CommAlgCat.of K A) ↔
    ∀ g : WithConv (MonoidAlgebra K M →ₐ[K] K),
      toConv ((IsScalarTower.toAlgHom K K A).comp
        (BialgHom.mapDomain π g).ofConv) * x =
        x * toConv ((IsScalarTower.toAlgHom K K A).comp
          (BialgHom.mapDomain π g).ofConv) := by
  rw [torusConjugationFixedHopfIdeal, mem_hopfAutomorphismFixed_iff]
  constructor
  · intro h g
    have hp := congrArg toConv (h g)
    change toConv (x.ofConv.comp (affineGroupConjugationAlgHom
      (BialgHom.mapDomain π g))) = toConv x.ofConv at hp
    rw [affineGroupConjugationAlgHom_point] at hp
    simpa only [ofConv_toConv] using
      (show _ from (mul_inv_eq_iff_eq_mul).mp hp)
  · intro h g
    apply WithConv.toConv_injective
    change toConv (x.ofConv.comp (affineGroupConjugationAlgHom
      (BialgHom.mapDomain π g))) = toConv x.ofConv
    rw [affineGroupConjugationAlgHom_point]
    have hg := h g
    calc
      _ = (x * toConv ((IsScalarTower.toAlgHom K K A).comp
            (BialgHom.mapDomain π g).ofConv)) *
            (toConv ((IsScalarTower.toAlgHom K K A).comp
              (BialgHom.mapDomain π g).ofConv))⁻¹ := by rw [hg]
      _ = x := by group

end ReductiveGroups
