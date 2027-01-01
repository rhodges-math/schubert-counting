module

public import SchubertCounting.ReductiveGroups.Groups.Generated.GaGeneratedTangentCriterion
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.CommonKernel
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Free
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Central.TensorProduct
public import Mathlib.Algebra.GroupWithZero.Action.Center
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Algebra.Order.Group.Subgroup
public import Mathlib.Algebra.Order.Hom.Units
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Data.Set.Pointwise.Support
public import Mathlib.GroupTheory.ClassEquation
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Algebraic.LinearIndependent
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.LittleWedderburn
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Commutator
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Generation
public import TauCeti.Algebra.Bialgebra.Generation
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Submodule
public import TauCeti.Algebra.Coalgebra.Subcomodule.PointSeparation
public import TauCeti.Algebra.Exact.Pi
public import TauCeti.Algebra.Group.Action.SemiconjBy
public import TauCeti.Algebra.Group.Center
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Normalizer
public import TauCeti.Algebra.Module.LinearMap.UnitSMul
public import TauCeti.Algebra.Module.Submodule.Superfluous
public import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
public import TauCeti.Data.Fin.PartialProd
public import TauCeti.Data.List.TakeDrop
public import TauCeti.Data.List.Zip
public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.GroupTheory.Divisible.Basic
public import TauCeti.GroupTheory.Divisible.Extension
public import TauCeti.GroupTheory.Divisible.FactorialRoots
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.GroupTheory.MonoidLocalization.GrothendieckGroup
public import TauCeti.GroupTheory.QuotientGroup.Basic
public import TauCeti.GroupTheory.QuotientGroup.KerEquiv
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
public import TauCeti.LinearAlgebra.Eigenspace.KernelChain
public import TauCeti.LinearAlgebra.Eigenspace.Semisimple
public import TauCeti.LinearAlgebra.End.Adjoin
public import TauCeti.LinearAlgebra.End.Idempotent
public import TauCeti.LinearAlgebra.End.TensorProduct
public import TauCeti.LinearAlgebra.Semisimple
public import TauCeti.LinearAlgebra.Unimodular
public import TauCeti.Order.CompactlyGenerated
public import TauCeti.RepresentationTheory.AsAlgebraHom
public import TauCeti.RepresentationTheory.Basic
public import TauCeti.RepresentationTheory.Finsupp
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
public import TauCeti.RepresentationTheory.Intertwining.Transport
public import TauCeti.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.LinearCharacter.Extension
public import TauCeti.RepresentationTheory.Quotient
public import TauCeti.RepresentationTheory.Rep.TensorShortExact
public import TauCeti.RepresentationTheory.Stabilizer
public import TauCeti.RingTheory.FiniteType.AlgHom
public import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints
public import TauCeti.RingTheory.Flat.Colinear
public import TauCeti.RingTheory.Ideal.Quotient.Defs
public import TauCeti.RingTheory.Semisimple.DoubleCentralizer
public import TauCeti.RingTheory.Semisimple.Schur
public import TauCeti.RingTheory.SimpleModule.Endomorphism
public import TauCeti.RingTheory.TensorProduct.PointSeparation
public import TauCeti.SetTheory.Cardinal.Finite
import all TauCeti.Algebra.AlgebraicGroup.Hopf.Map

/-!
# Ga Generated Point Closure

The Ga-generated subgroup is the reduced point closure of the subgroup
generated by its ordinary-point images. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups
open WithConv

universe u v
variable {K B : Type u} [Field K] [CharZero K]
  [CommRing B] [HopfAlgebra K B] {ι : Type v}

/-- The subgroup of original group points generated by every point of every
member of a family of additive-group morphisms. -/
def gaGeneratedPointSubgroup
    (f : ι → B →ₐc[K] SymmetricAlgebra K K) :
    Subgroup (WithConv (B →ₐ[K] K)) :=
  Subgroup.closure (⋃ i, Set.range (gaAffineGroupPoints (f i)))

/-- The generated Hopf ideal is exactly the ideal of functions vanishing on
the subgroup generated by the images on `K`-points. The polynomial
identity principle is used in the direction from point vanishing to the
coordinate Ga morphisms. -/
theorem gaGeneratedHopfIdeal_eq_vanishingIdeal
    (f : ι → B →ₐc[K] SymmetricAlgebra K K) :
    gaGeneratedHopfIdeal f =
      TauCeti.HopfIdeal.vanishingIdeal (gaGeneratedPointSubgroup f) := by
  apply le_antisymm
  · apply (TauCeti.HopfIdeal.le_vanishingIdeal_iff (gaGeneratedPointSubgroup f)
      (gaGeneratedHopfIdeal f)).mpr
    rw [gaGeneratedPointSubgroup, Subgroup.closure_le]
    intro g hg
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.mp hg
    apply (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff
      (CommHopfAlgCat.of K B) (gaGeneratedHopfIdeal f) (CommAlgCat.of K K) _).mpr
    intro b hb
    have hkill : f i b = 0 :=
      (gaMorphism_kills_hopfIdeal_iff (f i) (gaGeneratedHopfIdeal f)).mpr
        (fun c hc => gaGenerated_tangent_eq_zero_on_ideal f i c hc) b hb
    change ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := K) (A := K)).symm t).ofConv
      (f i b) = 0
    rw [hkill, map_zero]
  · apply (le_gaGeneratedHopfIdeal_iff_tangents f
      (TauCeti.HopfIdeal.vanishingIdeal (gaGeneratedPointSubgroup f))).mpr
    intro i b hb
    have hkill : ∀ c ∈ TauCeti.HopfIdeal.vanishingIdeal (gaGeneratedPointSubgroup f),
        f i c = 0 := by
      intro c hc
      apply (gaPolynomialEquiv K).injective
      have hpoly : gaPolynomialEquiv K (f i c) = 0 := by
        apply Polynomial.zero_of_eval_zero
        intro t
        rw [gaPolynomialEquiv_eval_point]
        have hpoint : gaAffineGroupPoints (f i) (Multiplicative.ofAdd t) ∈
            gaGeneratedPointSubgroup f := by
          apply Subgroup.subset_closure
          exact Set.mem_iUnion.mpr ⟨i, Set.mem_range_self _⟩
        exact (TauCeti.HopfIdeal.mem_vanishingIdeal (gaGeneratedPointSubgroup f) c).mp
          hc ⟨gaAffineGroupPoints (f i) (Multiplicative.ofAdd t), hpoint⟩
      simpa using hpoly
    exact (gaMorphism_kills_hopfIdeal_iff (f i)
      (TauCeti.HopfIdeal.vanishingIdeal (gaGeneratedPointSubgroup f))).mp hkill b hb

/-- The Ga-generated quotient is reduced, including for an empty
index type. -/
instance gaGeneratedQuotient_isReduced
    (f : ι → B →ₐc[K] SymmetricAlgebra K K) :
    IsReduced (CommHopfAlgCat.quotient (CommHopfAlgCat.of K B)
      (gaGeneratedHopfIdeal f)) := by
  rw [gaGeneratedHopfIdeal_eq_vanishingIdeal]
  infer_instance

end ReductiveGroups
