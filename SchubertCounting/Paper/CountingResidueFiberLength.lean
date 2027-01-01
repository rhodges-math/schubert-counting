module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.TensorProduct.Finite
public import Aesop.Constants
public import Aesop.Exception
public import Aesop.Forward.State.ApplyGoalDiff
public import Aesop.Forward.State.Initial
public import Aesop.Script.OptimizeSyntax
public import Aesop.Script.StructureDynamic
public import Aesop.Script.StructureStatic
public import Aesop.Script.UScriptToSScript
public import Aesop.Script.Util
public import Aesop.Search.Expansion.Basic
public import Aesop.Search.Expansion.Simp
public import Aesop.Search.Queue
public import Aesop.Tree.Free
public import Aesop.Tree.Stats
public import Aesop.Util.EqualUpToIds
public import Aesop.Util.Tactic
public import Aesop.Util.Tactic.Unfold
public import Aesop.Util.UnionFind
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import ImportGraph.Lean.Syntax
public import Init.Control.Option
public import Init.Control.Reader
public import Init.Control.State
public import Init.Control.StateRef
public import Init.Core
public import Init.Data.Repr
public import Lean.Compiler.IR.CompilerM
public import Lean.Data.Json.FromToJson.Extra
public import Lean.Elab.Attributes
public import Lean.Elab.ConfigEval.Commands
public import Lean.Elab.ConfigEval.DeriveEvalExpr
public import Lean.Elab.ConfigEval.DeriveEvalTerm
public import Lean.Elab.ConfigEval.MetaInstances
public import Lean.Elab.InfoTree.Types
public import Lean.Elab.Term
public import Lean.ExtraModUses
public import Lean.Meta.CollectMVars
public import Lean.Meta.CompletionName
public import Lean.Meta.DiscrTree.Main
public import Lean.Meta.Hint
public import Lean.Meta.SynthInstance
public import Lean.Meta.Tactic.Assert
public import Lean.Meta.Tactic.Clear
public import Lean.Meta.Tactic.Simp.Rewrite
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Transform
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Star.Pi
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.WithTopology

/-! # The dimensions and points of finite fibers -/

@[expose] public section

namespace Counting

open IsLocalRing TensorProduct

variable (k B : Type*) [Field k] [CommRing B] [Algebra k B] [Module.Finite k B]

/-- The length of a finite scheme as the sum of the dimensions of its local rings. -/
noncomputable def finiteSchemeLength : ℕ :=
  let _ : IsArtinianRing B := IsArtinianRing.of_finite k B
  let _ : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
  ∑ p : PrimeSpectrum B, Module.finrank k (Localization.AtPrime p.asIdeal)

private theorem finite_atPrime_of_finite (p : PrimeSpectrum B) :
    Module.Finite k (Localization.AtPrime p.asIdeal) := by
  classical
  let _ : IsArtinianRing B := IsArtinianRing.of_finite k B
  let e := (PrimeSpectrum.toPiLocalizationEquiv B).restrictScalars k
  let f : (∀ q : PrimeSpectrum B, Localization.AtPrime q.asIdeal) →ₗ[k]
      Localization.AtPrime p.asIdeal := LinearMap.proj p
  have hf : Function.Surjective f := fun x => ⟨Function.update 0 p x, Function.update_self ..⟩
  apply Module.Finite.of_surjective (f.comp e.toLinearEquiv.toLinearMap)
  intro x
  obtain ⟨y, rfl⟩ := hf x
  obtain ⟨z, rfl⟩ := e.surjective y
  exact ⟨z, rfl⟩

/-- Total local length equals the dimension of the finite coordinate algebra. -/
theorem finiteSchemeLength_eq_finrank :
    finiteSchemeLength k B = Module.finrank k B := by
  classical
  let _ : IsArtinianRing B := IsArtinianRing.of_finite k B
  let _ : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
  let _ (p : PrimeSpectrum B) := finite_atPrime_of_finite k B p
  let e := (PrimeSpectrum.toPiLocalizationEquiv B).restrictScalars k
  change (∑ p : PrimeSpectrum B, _) = _
  rw [← Module.finrank_pi_fintype]
  exact e.toLinearEquiv.finrank_eq.symm

variable [IsAlgClosed k]

/-- The primes of a finite algebra over an algebraically closed field are exactly its
points over that field, identified by their evaluation kernels. -/
noncomputable def finiteAlgebraPointEquivPrime :
    (B →ₐ[k] k) ≃ PrimeSpectrum B := by
  classical
  let f : (B →ₐ[k] k) → PrimeSpectrum B := fun a =>
    ⟨RingHom.ker (RingHomClass.toRingHom a), RingHom.ker_isPrime _⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    ext x
    have ha : x - algebraMap k B (a x) ∈ RingHom.ker (RingHomClass.toRingHom a) := by
      change a (x - algebraMap k B (a x)) = 0
      simp
    have hker : RingHom.ker (RingHomClass.toRingHom a) = RingHom.ker (RingHomClass.toRingHom b) :=
      congrArg PrimeSpectrum.asIdeal h
    rw [hker] at ha
    change b (x - algebraMap k B (a x)) = 0 at ha
    rw [map_sub, b.commutes, Algebra.algebraMap_self, RingHom.id_apply] at ha
    exact (sub_eq_zero.mp ha).symm
  · intro p
    let A := B ⧸ p.asIdeal
    let e : k ≃ₐ[k] A := AlgEquiv.ofBijective (Algebra.ofId k A)
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k p.asIdeal), ?_⟩
    apply PrimeSpectrum.ext
    ext x
    change e.symm (Ideal.Quotient.mk p.asIdeal x) = 0 ↔ x ∈ p.asIdeal
    rw [← map_zero e.symm, e.symm.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- On a reduced finite scheme over an algebraically closed field, length counts points
without multiplicity. -/
theorem finite_reduced_points_card [IsReduced B] :
    Nat.card (B →ₐ[k] k) = finiteSchemeLength k B := by
  classical
  let _ : IsArtinianRing B := IsArtinianRing.of_finite k B
  let _ : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
  have hp (p : PrimeSpectrum B) : Module.finrank k (Localization.AtPrime p.asIdeal) = 1 := by
    let L := Localization.AtPrime p.asIdeal
    let _ : Module.Finite k L := finite_atPrime_of_finite k B p
    let _ : IsArtinianRing L := IsArtinianRing.of_finite k L
    let _ : Field L := (IsArtinianRing.isField_of_isReduced_of_isLocalRing L).toField
    let e : k ≃ₐ[k] L := AlgEquiv.ofBijective (Algebra.ofId k L)
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]
  rw [Nat.card_congr (finiteAlgebraPointEquivPrime k B), Nat.card_eq_fintype_card]
  change _ = ∑ p : PrimeSpectrum B, _
  simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_id]

variable {R K C : Type*} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]
  [CommRing C] [Algebra R C] [Module.Free R C] [Module.Finite R C]

end Counting
