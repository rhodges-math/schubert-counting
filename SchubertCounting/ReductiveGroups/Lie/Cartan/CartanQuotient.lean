module

public import Mathlib.Algebra.Lie.CartanSubalgebra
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Bilinear
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.Peel
public import Mathlib.Tactic.TypeStar

/-!
# Cartan Quotient

Cartan subalgebras contain the center, and descend along surjective
Lie maps whose kernel they contain. This preserves the original quotient. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

variable {R L Q : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing Q] [LieAlgebra R Q]

/-- Every central vector lies in each Cartan subalgebra. -/
theorem center_le_cartan (H : LieSubalgebra R L) [H.IsCartanSubalgebra] :
    (LieAlgebra.center R L : LieSubalgebra R L) ≤ H := by
  intro z hz
  rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H)]
  apply (H.mem_normalizer_iff' z).mpr
  intro y _
  have hzero := (LieModule.mem_maxTrivSubmodule (R := R) (L := L) (M := L) z).mp hz y
  rw [hzero]
  exact H.zero_mem

/-- A Cartan subalgebra descends to the image under a surjective Lie
map when it contains that map's kernel. -/
theorem cartan_map_of_surjective
    (f : L →ₗ⁅R⁆ Q) (hf : Function.Surjective f)
    (H : LieSubalgebra R L) [H.IsCartanSubalgebra]
    (hker : (f.ker : LieSubalgebra R L) ≤ H) :
    (H.map f).IsCartanSubalgebra := by
  have hpre (x : L) : f x ∈ H.map f ↔ x ∈ H := by
    constructor
    · intro hx
      obtain ⟨y, hy, hfy⟩ := (H.mem_map f (f x)).mp hx
      have hdiff : x - y ∈ (f.ker : LieSubalgebra R L) := by
        change f (x - y) = 0
        rw [map_sub, hfy, sub_self]
      simpa only [sub_add_cancel] using H.add_mem (hker hdiff) hy
    · intro hx
      exact (H.mem_map f (f x)).mpr ⟨x, hx, rfl⟩
  let fH : H →ₗ⁅R⁆ H.map f :=
    { toFun := fun y => ⟨f y, (hpre y).mpr y.property⟩
      map_add' := by intros; apply Subtype.ext; apply map_add
      map_smul' := by intros; apply Subtype.ext; apply map_smul
      map_lie' := by intros; apply Subtype.ext; apply LieHom.map_lie }
  have hfH : Function.Surjective fH := by
    intro q
    obtain ⟨x, hx, hfx⟩ := (H.mem_map f q).mp q.property
    exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩
  refine ⟨hfH.lieAlgebra_isNilpotent, le_antisymm ?_ (H.map f).le_normalizer⟩
  intro q hq
  obtain ⟨x, rfl⟩ := hf q
  apply (hpre x).mpr
  rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H)]
  apply (H.mem_normalizer_iff x).mpr
  intro y hy
  apply (hpre ⁅x, y⁆).mp
  rw [LieHom.map_lie]
  exact ((H.map f).mem_normalizer_iff (f x)).mp hq (f y) ((hpre y).mpr hy)

end ReductiveGroups
