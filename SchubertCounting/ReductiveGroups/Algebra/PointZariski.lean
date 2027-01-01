module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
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
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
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

/-!
# Point Zariski

The Zariski topology on the `K`-points `A →ₐ[K] K` of a `K`-algebra
`A`, induced from `PrimeSpectrum A` through kernels. Its closed sets are
exactly the common zero loci of subsets of `A`; algebra maps induce
continuous maps on points; and the closure of a set of points is the zero
locus of the functions vanishing on it. -/

@[expose] public section

namespace ReductiveGroups

open Topology

variable (K : Type*) {A A' : Type*} [Field K] [CommRing A] [Algebra K A]
  [CommRing A'] [Algebra K A']

/-- The common zero locus of `S ⊆ A` among the `K`-points of `A`. -/
def pointZeroLocus (S : Set A) : Set (A →ₐ[K] K) :=
  {φ | ∀ f ∈ S, φ f = 0}

variable {K}

/-- The kernel of a `K`-point `φ : A →ₐ[K] K`, as a point of `PrimeSpectrum A`. -/
def pointZariskiPrime (φ : A →ₐ[K] K) : PrimeSpectrum A :=
  ⟨RingHom.ker φ.toRingHom, RingHom.ker_isPrime _⟩

/-- The Zariski topology on the `K`-points of `A`: the topology induced from
`PrimeSpectrum A` along `φ ↦ ker φ`. It is deliberately not an instance. -/
@[instance_reducible] def pointZariskiTopology : TopologicalSpace (A →ₐ[K] K) :=
  TopologicalSpace.induced pointZariskiPrime inferInstance

/-- The preimage of `PrimeSpectrum.zeroLocus S` under `φ ↦ ker φ` is the
point zero locus of `S`. -/
theorem pointZariskiPrime_preimage_zeroLocus (S : Set A) :
    (pointZariskiPrime (K := K)) ⁻¹' PrimeSpectrum.zeroLocus S = pointZeroLocus K S := by
  ext φ
  simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, pointZeroLocus,
    Set.mem_ofPred_eq, Set.subset_def]
  rfl

/-- A subset of `K`-points is closed for `pointZariskiTopology` if and only if
it is the point zero locus of some subset of `A`. -/
theorem pointZariski_isClosed_iff (s : Set (A →ₐ[K] K)) :
    IsClosed[pointZariskiTopology] s ↔ ∃ S : Set A, s = pointZeroLocus K S := by
  rw [pointZariskiTopology, isClosed_induced_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨S, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus t).mp ht
    exact ⟨S, pointZariskiPrime_preimage_zeroLocus S⟩
  · rintro ⟨S, rfl⟩
    exact ⟨PrimeSpectrum.zeroLocus S, PrimeSpectrum.isClosed_zeroLocus S,
      pointZariskiPrime_preimage_zeroLocus S⟩

/-- Every point zero locus is closed for `pointZariskiTopology`. -/
theorem pointZariski_isClosed_zeroLocus (S : Set A) :
    IsClosed[pointZariskiTopology] (pointZeroLocus K S) :=
  (pointZariski_isClosed_iff _).mpr ⟨S, rfl⟩

/-- Point zero loci are antitone in the subset of `A`. -/
theorem pointZeroLocus_anti {S T : Set A} (h : S ⊆ T) :
    pointZeroLocus K T ⊆ pointZeroLocus K S :=
  fun _ hφ f hf => hφ f (h hf)

/-- Pulling back along an algebra map `ψ : A →ₐ[K] A'` sends the point zero
locus of `S ⊆ A` to the point zero locus of `ψ '' S`. -/
theorem pointZeroLocus_preimage_comp (ψ : A →ₐ[K] A') (S : Set A) :
    (fun φ : A' →ₐ[K] K => φ.comp ψ) ⁻¹' pointZeroLocus K S =
      pointZeroLocus K (ψ '' S) := by
  ext φ
  simp [pointZeroLocus]

/-- An algebra map `ψ : A →ₐ[K] A'` induces a continuous map
`φ ↦ φ.comp ψ` on `K`-points for the point Zariski topologies. -/
theorem pointZariski_continuous_comp (ψ : A →ₐ[K] A') :
    Continuous[pointZariskiTopology, pointZariskiTopology]
      (fun φ : A' →ₐ[K] K => φ.comp ψ) := by
  let _ : TopologicalSpace (A →ₐ[K] K) := pointZariskiTopology
  let _ : TopologicalSpace (A' →ₐ[K] K) := pointZariskiTopology
  rw [continuous_iff_isClosed]
  intro s hs
  obtain ⟨S, rfl⟩ := (pointZariski_isClosed_iff s).mp hs
  rw [pointZeroLocus_preimage_comp]
  exact pointZariski_isClosed_zeroLocus _

end ReductiveGroups
