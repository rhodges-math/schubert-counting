module

public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupSubgroups
public import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive
public import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
public import Mathlib.Algebra.GroupWithZero.Torsion
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Order.Extension.Linear
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.Finiteness.Quotient
public import Mathlib.RingTheory.Ideal.NatInt
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Baire.CompleteMetrizable
public import TauCeti.Algebra.Algebra.Subalgebra.Matrix
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.Dimension
public import TauCeti.Algebra.AlgebraicGroup.Trivial
public import TauCeti.Algebra.BigOperators.Finset.Filter
public import TauCeti.Algebra.BigOperators.Finset.Powerset
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
public import TauCeti.Algebra.DualNumber.Convolution
public import TauCeti.Algebra.Exact.Ladder
public import TauCeti.Algebra.Group.Coprime
public import TauCeti.Algebra.Group.Primary.Basic
public import TauCeti.Algebra.Group.Torsion
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Connected
public import TauCeti.Algebra.Module.FinitePresentation
public import TauCeti.Algebra.Module.LocalizedModule.Map
public import TauCeti.Algebra.Module.Torsion.Int
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.Algebra.Module.Torsion.Snake
public import TauCeti.Algebra.Order.BigOperators.Fin
public import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Finset
public import TauCeti.Algebra.Order.GroupWithZero.Basic
public import TauCeti.Algebra.Star.Basic
public import TauCeti.AlgebraicGeometry.AugmentationPoint.ConnectedComponent
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
public import TauCeti.CategoryTheory.Yoneda
public import TauCeti.Data.Finset.Basic
public import TauCeti.Data.Finset.Card
public import TauCeti.Data.Fintype.Card.Embedding
public import TauCeti.Data.Nat.GCD
public import TauCeti.Data.Set.PowersetCard
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists
public import TauCeti.LinearAlgebra.ExtensionBasis
public import TauCeti.LinearAlgebra.FiniteDimensional.LinearMap
public import TauCeti.LinearAlgebra.LinearIndependent.SpanEq
public import TauCeti.LinearAlgebra.LinearMap.Comp
public import TauCeti.LinearAlgebra.Matrix.Congruence
public import TauCeti.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
public import TauCeti.LinearAlgebra.Matrix.Intertwining
public import TauCeti.LinearAlgebra.Quotient.Nilpotent
public import TauCeti.LinearAlgebra.Submodule.InfSup
public import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Torsion
public import TauCeti.LinearAlgebra.Trace.Nondegenerate
public import TauCeti.Logic.Function.Basic
public import TauCeti.Order.Preorder.Finite
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Unipotent.Quotient
public import TauCeti.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.Derivation.Ideal
public import TauCeti.RingTheory.Extension.Cotangent.Vanishing
public import TauCeti.RingTheory.FiniteType.AlgHom
public import TauCeti.RingTheory.Finiteness.Nakayama.Basic
public import TauCeti.RingTheory.Flat.Pi
public import TauCeti.RingTheory.Ideal.Pure
public import TauCeti.RingTheory.Jacobson.Basic
public import TauCeti.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Localization.Module
public import TauCeti.RingTheory.RingHom.SquareZero
public import TauCeti.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.Spectrum.Prime.Point
import all TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import all TauCeti.Algebra.AlgebraicGroup.Torus.Maximal
import all TauCeti.Algebra.AlgebraicGroup.Borel.Basic
import all TauCeti.Algebra.Bialgebra.Quotient

/-!
# Split tori as reductive group data

A torus is its own maximal torus and its own Borel subgroup. The coordinate
Hopf algebra of a finite-rank split torus therefore forms reductive group data
with both defining ideals zero and with the identity splitting map.

## Main definitions

* `ReductiveGroups.SplitTorus.groupData`: the split torus on a finite index type.

## Main results

* `ReductiveGroups.torus_isMaximalTorus_bot`: a torus is its own maximal torus.
* `ReductiveGroups.torus_isBorel_bot`: a torus is its own Borel subgroup.
-/

@[expose] public section

noncomputable section

namespace ReductiveGroups

open TauCeti CategoryTheory

universe u

variable {K : Type u} [Field K]

/-- A torus is its own maximal torus. -/
theorem torus_isMaximalTorus_bot (H : FiniteTypeCommHopfAlgCat.{u, u} K)
    (hH : torusCommHopfAlgProperty K H) : HopfIdeal.IsMaximalTorus K H.obj ⊥ := by
  refine ⟨?_, fun _ _ _ => bot_le⟩
  exact (torusCommHopfAlgProperty K).prop_of_iso
    (FiniteTypeCommHopfAlgCat.quotientBotIso H).symm hH

private theorem torus_isBorelOverAlgClosed_bot [IsAlgClosed K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} K) (hH : torusCommHopfAlgProperty K H) :
    HopfIdeal.IsBorelOverAlgClosed K H ⊥ := by
  refine ⟨inferInstance, ?_, fun _ _ _ => bot_le⟩
  apply HopfIdeal.torusCommHopfAlgProperty.isBorelCandidate
  exact (torusCommHopfAlgProperty K).prop_of_iso
    (FiniteTypeCommHopfAlgCat.quotientBotIso H).symm hH

/-- A torus is its own Borel subgroup over every field. -/
theorem torus_isBorel_bot (H : FiniteTypeCommHopfAlgCat.{u, u} K)
    (hH : torusCommHopfAlgProperty K H) : HopfIdeal.IsBorel K H.obj ⊥ := by
  apply (HopfIdeal.isBorel_iff_isBorelOverAlgClosed_baseChange K H.obj ⊥).mpr
  rw [CommHopfAlgCat.baseChangeHopfIdeal_bot]
  let H' := FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure K) H
  have hsplit : splitTorusCommHopfAlgProperty (AlgebraicClosure K) H' := hH
  exact torus_isBorelOverAlgClosed_bot H' (hsplit.torus _ _)

namespace SplitTorus

variable (K) (ι : Type u) [Finite ι]

/-- The split torus on a finite index type, with itself as maximal torus and Borel subgroup. -/
def groupData : ReductiveGroupData K where
  coordinateAlgebra := DiagonalizableGroup.coordinateRing K (TauCeti.SplitTorus.characterGroup ι)
  torusIndex := ι
  finiteIndex := inferInstance
  torusIdeal := ⊥
  borelIdeal := ⊥
  borel_le_torus := le_rfl
  isMaximalTorus := torus_isMaximalTorus_bot _
    ((TauCeti.SplitTorus.splitTorus_coordinateRing K ι).torus _ _)
  isBorel := torus_isBorel_bot _
    ((TauCeti.SplitTorus.splitTorus_coordinateRing K ι).torus _ _)
  torusSplit := BialgHom.id K _
  split_surjective := Function.surjective_id
  split_eq_zero := by
    intro a
    simp only [BialgHom.id_apply, HopfIdeal.bot_toIdeal, Ideal.mem_bot]
  reductive := (TauCeti.SplitTorus.splitTorus_coordinateRing K ι).reductive

end SplitTorus

namespace ReductiveGroupData

variable (G : ReductiveGroupData K)

private def torusDataSplit : G.torusAlgebra →ₐc[K]
    MonoidAlgebra K (Multiplicative (G.torusIndex →₀ ℤ)) :=
  Bialgebra.Quotient.liftBialgHom G.torusIdeal.toIdeal G.torusSplit
    (fun a ha => (G.split_eq_zero a).mpr ha)

private theorem torusDataSplit_surjective : Function.Surjective G.torusDataSplit := by
  intro y
  obtain ⟨a, ha⟩ := G.split_surjective y
  refine ⟨Ideal.Quotient.mkₐ K G.torusIdeal.toIdeal a, ?_⟩
  change G.torusSplit a = y
  exact ha

private theorem torusDataSplit_eq_zero (a : G.torusAlgebra) :
    G.torusDataSplit a = 0 ↔ a = 0 := by
  refine Quotient.inductionOn a ?_
  intro a
  change G.torusSplit a = 0 ↔ Ideal.Quotient.mk G.torusIdeal.toIdeal a = 0
  rw [G.split_eq_zero, Ideal.Quotient.eq_zero_iff_mem]

end ReductiveGroupData

end ReductiveGroups
