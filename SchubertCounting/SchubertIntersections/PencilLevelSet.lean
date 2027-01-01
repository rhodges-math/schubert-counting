module

public import Mathlib.Topology.Instances.Complex
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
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
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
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
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Algebra.UniformRing
public import Mathlib.Topology.WithTopology

/-! # Restricting a local coordinate chart to a fixed first coordinate -/

@[expose] public section

namespace SchubertIntersections

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- Restrict a chart `e` to the subtype `D` with values in `F`, using a continuous map
`insert : F → Y` with continuous left inverse `drop` whose image contains the chart values
on `D`. -/
noncomputable def restrictChart {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph E Y) {D : E → Prop} (base : Subtype D)
    (insert : F → Y) (drop : Y → F) (hcont : Continuous insert) (hdrop : Continuous drop)
    (hinsert : ∀ x : Subtype D, insert (drop (e x.val)) = e x.val)
    (hinv : ∀ y, insert y ∈ e.target → D (e.symm (insert y)))
    (hleft : Function.LeftInverse drop insert) : OpenPartialHomeomorph (Subtype D) F := by
  classical
  let inverse (y : F) : Subtype D :=
    if hy : insert y ∈ e.target then ⟨e.symm (insert y), hinv y hy⟩ else base
  have hinverse (y : F) (hy : insert y ∈ e.target) :
      (inverse y).val = e.symm (insert y) := by
    simp only [inverse, dite_eq_left hy]
  refine
    { toPartialEquiv :=
        { toFun := fun x => drop (e x.val)
          invFun := inverse
          source := Subtype.val ⁻¹' e.source
          target := insert ⁻¹' e.target
          map_source' := ?_
          map_target' := ?_
          left_inv' := ?_
          right_inv' := ?_ }
      open_source := e.open_source.preimage continuous_subtypeVal
      open_target := e.open_target.preimage hcont
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · intro x hx
    change insert (drop (e x.val)) ∈ e.target
    rw [hinsert x]
    exact e.map_source hx
  · intro y hy
    change (inverse y).val ∈ e.source
    rw [hinverse y hy]
    exact e.map_target hy
  · intro x hx
    have ht : insert (drop (e x.val)) ∈ e.target := by
      rw [hinsert x]
      exact e.map_source hx
    apply Subtype.ext
    change (inverse (drop (e x.val))).val = x.val
    rw [hinverse _ ht, hinsert x, e.left_inv hx]
  · intro y hy
    rw [hinverse y hy, e.right_inv hy, hleft]
  · exact hdrop.comp_continuousOn
      (e.continuousOn.comp continuous_subtypeVal.continuousOn (fun _ hx => hx))
  · exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr <|
      (e.continuousOn_symm.comp hcont.continuousOn (fun _ hy => hy)).congr hinverse

/-- Fixing the first output coordinate restricts a chart to its scalar section. -/
noncomputable def pencilFixedCoordinate (e : OpenPartialHomeomorph E (F × ℂ)) (a : F)
    (base : {x : E // (e x).1 = a}) : OpenPartialHomeomorph {x : E // (e x).1 = a} ℂ :=
  restrictChart e base (fun t => (a, t)) Prod.snd
    (continuous_const.prodMk continuous_id) continuous_snd
    (fun x => Prod.ext x.prop.symm rfl)
    (fun _ ht => by rw [e.right_inv ht])
    (fun _ => rfl)

end SchubertIntersections
