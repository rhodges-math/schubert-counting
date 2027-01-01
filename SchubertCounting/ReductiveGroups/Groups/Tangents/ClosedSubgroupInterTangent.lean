module

public import SchubertCounting.ReductiveGroups.Groups.Tangents.SurjectiveTangentDescent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import Init.Data.Repr
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Module.SnakeLemma
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Ideal.IsPrincipal
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Topology.WithTopology
public import TauCeti.Algebra.HopfAlgebra.TensorShear
public import TauCeti.Algebra.Module.LinearMap.EndQuotient
public import TauCeti.Algebra.Module.LocalizedModule.Basic
public import TauCeti.Algebra.Module.Projective.LinearMap
public import TauCeti.Algebra.Module.Submodule.Map
public import TauCeti.GroupTheory.Index.Exact
public import TauCeti.LinearAlgebra.Dual.Divisibility
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.LinearAlgebra.Isomorphisms
public import TauCeti.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Tower
public import TauCeti.RingTheory.Flat.FractionRing
public import TauCeti.RingTheory.Flat.NonZeroDivisors
public import TauCeti.RingTheory.Flat.TensorProduct
public import TauCeti.RingTheory.Flat.TorsionFree
public import TauCeti.RingTheory.Ideal.Colon
public import TauCeti.RingTheory.Regular.IsSMulRegular
public import TauCeti.RingTheory.RingHom.Quotient
public import TauCeti.RingTheory.TensorProduct.IsIntegral
public import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Closed Subgroup Intersection Tangent

The tangent of a scheme-theoretic intersection of closed affine
subgroups is the intersection of their tangent images. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

variable {K B : Type*} [Field K] [CommRing B] [HopfAlgebra K B]

/-- Tangent membership for the original quotient by a Hopf ideal. -/
theorem tangent_mem_hopfQuotient_iff
    (I : TauCeti.HopfIdeal K B)
    (d : Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K)) :
    d ∈ (TauCeti.derivationCompLieHom (B := K)
      (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of K B) I).hom).range ↔
      ∀ b ∈ I, d b = 0 := by
  rw [tangent_mem_range_iff_kills_kernel _
    (CommHopfAlgCat.mkQuotient_surjective (CommHopfAlgCat.of K B) I)]
  have hq (b : B) :
      (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of K B) I).hom b = 0 ↔
        b ∈ I :=
    CommHopfAlgCat.mkQuotient_eq_zero_iff (CommHopfAlgCat.of K B) I b
  simp only [hq]

/-- Ideal sum is the scheme-theoretic subgroup intersection, and
its quotient differential has exactly the intersection tangent image. -/
theorem hopfQuotient_sup_tangentImage
    (I J : TauCeti.HopfIdeal K B) :
    (TauCeti.derivationCompLieHom (B := K)
      (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of K B) (I ⊔ J)).hom).range =
    (TauCeti.derivationCompLieHom (B := K)
      (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of K B) I).hom).range ⊓
    (TauCeti.derivationCompLieHom (B := K)
      (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of K B) J).hom).range := by
  ext d
  change (d ∈ (TauCeti.derivationCompLieHom (B := K)
      (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of K B) (I ⊔ J)).hom).range) ↔
    (d ∈ (TauCeti.derivationCompLieHom (B := K)
      (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of K B) I).hom).range ∧
     d ∈ (TauCeti.derivationCompLieHom (B := K)
      (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of K B) J).hom).range)
  rw [tangent_mem_hopfQuotient_iff (K := K) (B := B) (I ⊔ J) d,
    tangent_mem_hopfQuotient_iff (K := K) (B := B) I d,
    tangent_mem_hopfQuotient_iff (K := K) (B := B) J d]
  constructor
  · intro h
    exact ⟨fun b hb => h b (Ideal.mem_sup_left hb),
      fun b hb => h b (Ideal.mem_sup_right hb)⟩
  · rintro ⟨hI, hJ⟩ b hb
    obtain ⟨a, ha, c, hc, rfl⟩ := TauCeti.HopfIdeal.mem_sup.mp hb
    rw [map_add, hI a ha, hJ c hc, add_zero]

end ReductiveGroups
