module

public import Mathlib.LinearAlgebra.JordanChevalley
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
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Dynamics.Newton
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
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Jordan Invariant Submodule

Invariant subspaces are preserved by both commuting Jordan parts.
The locally finite version applies to an infinite coordinate algebra by
restricting to finite-dimensional subspaces. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- For these parameters,

```lean
P ∈ g.invtSubmodule
```
-/
theorem invariantSubmodule_of_mem_adjoin
    {f g : Module.End K V} {P : Submodule K V}
    (hP : P ∈ f.invtSubmodule) (hg : g ∈ Algebra.adjoin K {f}) :
    P ∈ g.invtSubmodule := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    have hx' : x = f := Set.mem_singleton_iff.mp hx
    simpa only [hx'] using hP
  | algebraMap r =>
    intro v hv
    change r • v ∈ P
    exact P.smul_mem r hv
  | add x y _ _ hx hy =>
    intro v hv
    exact P.add_mem (hx hv) (hy hv)
  | mul x y _ _ hx hy =>
    intro v hv
    exact hx (hy hv)

/-- Uniqueness identifies any given commuting Jordan decomposition with the
polynomial decomposition, so its parts preserve every invariant subspace. -/
theorem invariantSubmodule_jordanParts [FiniteDimensional K V] [PerfectField K]
    {f n s : Module.End K V} (hn : IsNilpotent n) (hs : s.IsSemisimple)
    (hc : Commute n s) (h : f = n + s)
    {P : Submodule K V} (hP : P ∈ f.invtSubmodule) :
    P ∈ n.invtSubmodule ∧ P ∈ s.invtSubmodule := by
  obtain ⟨n', hn', s', hs', hn'nil, hs'ss, heq⟩ :=
    f.exists_isNilpotent_isSemisimple
  have hcs : Commute f s' :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hs' (Commute.refl f)
  have hcn : Commute n' s' :=
    (Algebra.commute_of_mem_adjoin_singleton_of_commute hn' hcs.symm).symm
  obtain ⟨en, es⟩ := Module.End.isNilpotent_isSemisimple_unique
    hn hs hn'nil hs'ss hc hcn (h.symm.trans heq)
  rw [en, es]
  exact ⟨invariantSubmodule_of_mem_adjoin hP hn',
    invariantSubmodule_of_mem_adjoin hP hs'⟩

/-- A finite invariant subspace containing a vector is enough to transfer
invariance of another subspace to each Jordan part at that vector. -/
theorem invariantSubmodule_jordanParts_at [PerfectField K]
    {f n s : Module.End K V} (hc : Commute n s) (h : f = n + s)
    {P W : Submodule K V} [FiniteDimensional K W]
    (hP : P ∈ f.invtSubmodule)
    (hnW : W ∈ n.invtSubmodule) (hsW : W ∈ s.invtSubmodule)
    (hn : IsNilpotent (n.restrict hnW))
    (hs : Module.End.IsSemisimple (s.restrict hsW))
    {v : V} (hvP : v ∈ P) (hvW : v ∈ W) :
    n v ∈ P ∧ s v ∈ P := by
  have hfW : W ∈ f.invtSubmodule := by
    intro x hx
    change f x ∈ W
    rw [h, LinearMap.add_apply]
    exact W.add_mem (hnW hx) (hsW hx)
  have hrestrict : f.restrict hfW = n.restrict hnW + s.restrict hsW := by
    ext x
    exact DFunLike.congr_fun h (x : V)
  have hcommute : Commute (n.restrict hnW) (s.restrict hsW) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun hc.eq (x : V)
  have hPW : P.comap W.subtype ∈ Module.End.invtSubmodule (f.restrict hfW) := by
    intro x hx
    exact hP hx
  obtain ⟨hPn, hPs⟩ := invariantSubmodule_jordanParts hn hs hcommute hrestrict hPW
  exact ⟨hPn (show (⟨v, hvW⟩ : W) ∈ P.comap W.subtype from hvP),
    hPs (show (⟨v, hvW⟩ : W) ∈ P.comap W.subtype from hvP)⟩

end ReductiveGroups
