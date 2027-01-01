module

public import SchubertCounting.GroupActions.Varieties.AffineMultiplication
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Module.SnakeLemma
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.SModEq.Pow
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Ideal.IsPrincipal
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.MvPolynomial.Tower
public import TauCeti.Algebra.HopfAlgebra.TensorShear
public import TauCeti.Algebra.Module.LinearMap.EndQuotient
public import TauCeti.Algebra.Module.LocalizedModule.Basic
public import TauCeti.Algebra.Module.Projective.LinearMap
public import TauCeti.Algebra.Module.Submodule.Map
public import TauCeti.Data.Fin.SuccAbove
public import TauCeti.Data.Fin.Tuple.Basic
public import TauCeti.GroupTheory.Index.Exact
public import TauCeti.LinearAlgebra.Dual.Divisibility
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.LinearAlgebra.Isomorphisms
public import TauCeti.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.Submodule.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Tower
public import TauCeti.RingTheory.Flat.FractionRing
public import TauCeti.RingTheory.Flat.NonZeroDivisors
public import TauCeti.RingTheory.Flat.TensorProduct
public import TauCeti.RingTheory.Flat.TorsionFree
public import TauCeti.RingTheory.Ideal.Colon
public import TauCeti.RingTheory.Ideal.Extended
public import TauCeti.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Ideal.Span.Pair
public import TauCeti.RingTheory.Regular.IsSMulRegular
public import TauCeti.RingTheory.Regular.Pair
public import TauCeti.RingTheory.RingHom.Quotient
public import TauCeti.RingTheory.TensorProduct.IsIntegral
public import TauCeti.RingTheory.TensorProduct.Quotient
import all TauCeti.Algebra.AlgebraicGroup.Hopf.Map

/-!
# Multiplication of disjoint closed subgroups

The quotient Hopf algebras identify subgroup points with their ambient images. Disjointness
of these images makes multiplication injective, and tensor-product coordinates transfer
this injectivity to the rational points of the affine product.

## Main results

* `GroupActions.quotientMulMap_injective`: injectivity on rational points of the product.
-/

@[expose] public section

namespace GroupActions

noncomputable section

open TauCeti
open scoped TensorProduct

universe u

variable {K H : Type u} [CommRing K] [CommRing H] [HopfAlgebra K H]

/-- Multiplication of closed subgroups with disjoint rational points is injective on points. -/
theorem quotientMulMap_injective (I J : HopfIdeal K H)
    (h : Disjoint
      (CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of K H) I (CommAlgCat.of K K))
      (CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of K H) J (CommAlgCat.of K K))) :
    Function.Injective (fun p : (H ⧸ I.toIdeal) ⊗[K] (H ⧸ J.toIdeal) →ₐ[K] K =>
      p.comp (affineMulMap
        (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of K H) I).hom.toAlgHom
        (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of K H) J).hom.toAlgHom)) := by
  let qI := (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of K H) I).hom
  let qJ := (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of K H) J).hom
  let eI := MonoidHom.ofInjective
    (f := (CommHopfAlgCat.quotientPointsHom
      (CommHopfAlgCat.of K H) I (CommAlgCat.of K K)).hom)
    (CommHopfAlgCat.quotientPointsHom_injective _ _ _)
  let eJ := MonoidHom.ofInjective
    (f := (CommHopfAlgCat.quotientPointsHom
      (CommHopfAlgCat.of K H) J (CommAlgCat.of K K)).hom)
    (CommHopfAlgCat.quotientPointsHom_injective _ _ _)
  have hprod : Function.Injective (fun p :
      ((H ⧸ I.toIdeal) →ₐ[K] K) × ((H ⧸ J.toIdeal) →ₐ[K] K) =>
      WithConv.toConv (p.1.comp qI.toAlgHom) *
        WithConv.toConv (p.2.comp qJ.toAlgHom)) := by
    intro p q hpq
    have he : (eI (WithConv.toConv p.1), eJ (WithConv.toConv p.2)) =
        (eI (WithConv.toConv q.1), eJ (WithConv.toConv q.2)) :=
      Subgroup.mul_injective_of_disjoint h hpq
    exact Prod.ext
      (WithConv.toConv_injective (eI.injective (congrArg Prod.fst he)))
      (WithConv.toConv_injective (eJ.injective (congrArg Prod.snd he)))
  intro p q hpq
  let e := tensorAlgebraPointsEquiv K (H ⧸ I.toIdeal) (H ⧸ J.toIdeal)
  apply e.injective
  apply hprod
  apply WithConv.ofConv_injective
  have hp := affineMulMap_points qI.toAlgHom qJ.toAlgHom (e p)
  have hq := affineMulMap_points qI.toAlgHom qJ.toAlgHom (e q)
  rw [show (tensorAlgebraPointsEquiv K (H ⧸ I.toIdeal) (H ⧸ J.toIdeal)).symm (e p) = p
    from e.symm_apply_apply p] at hp
  rw [show (tensorAlgebraPointsEquiv K (H ⧸ I.toIdeal) (H ⧸ J.toIdeal)).symm (e q) = q
    from e.symm_apply_apply q] at hq
  exact hp.symm.trans (hpq.trans hq)

end

end GroupActions
