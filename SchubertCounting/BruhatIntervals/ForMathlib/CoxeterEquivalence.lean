module

public import TauCeti.GroupTheory.Coxeter.Bruhat.Basic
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
public import Lean.Meta.Tactic.Simp.Attr
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Transform
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar
public import TauCeti.Algebra.Group.Subgroup.ZPowers
public import TauCeti.GroupTheory.Coxeter.Length

/-! # Transport through an equivalence of simple generators -/

@[expose] public section

namespace CoxeterSystem

variable {S T W V : Type*} [Group W] [Group V]
  {M : CoxeterMatrix S} {N : CoxeterMatrix T}
  (cs : CoxeterSystem M W) (ds : CoxeterSystem N V)

/-- A homomorphism preserving the simple generators preserves evaluation of mapped words. -/
theorem wordProd_map_of_simple (f : W →* V) (index : S → T)
    (hsimple : ∀ i, f (cs.simple i) = ds.simple (index i)) (word : List S) :
    f (cs.wordProd word) = ds.wordProd (word.map index) := by
  induction word with
  | nil => simp only [wordProd_nil, map_one, List.map_nil]
  | cons i word ih =>
    rw [wordProd_cons, map_mul, hsimple, ih, List.map_cons, wordProd_cons]

/-- A homomorphism preserving simple generators cannot increase Coxeter length. -/
theorem length_le_of_simple (f : W →* V) (index : S → T)
    (hsimple : ∀ i, f (cs.simple i) = ds.simple (index i)) (w : W) :
    ds.length (f w) ≤ cs.length w := by
  obtain ⟨word, hred, rfl⟩ := cs.exists_isReduced w
  rw [wordProd_map_of_simple cs ds f index hsimple]
  simpa only [List.length_map, ← hred.eq] using ds.length_wordProd_le (word.map index)

/-- A group isomorphism and simple-index equivalence preserve Coxeter length. -/
theorem length_eq_of_simple_equiv (f : W ≃* V) (index : S ≃ T)
    (hsimple : ∀ i, f (cs.simple i) = ds.simple (index i)) (w : W) :
    ds.length (f w) = cs.length w := by
  have hback : ∀ j, f.symm (ds.simple j) = cs.simple (index.symm j) := by
    intro j
    apply f.injective
    rw [f.apply_symm_apply, hsimple, index.apply_symm_apply]
  have hupper : ds.length (f w) ≤ cs.length w :=
    length_le_of_simple cs ds f.toMonoidHom index hsimple w
  have hlower : cs.length (f.symm (f w)) ≤ ds.length (f w) :=
    length_le_of_simple ds cs f.symm.toMonoidHom index.symm hback (f w)
  exact le_antisymm hupper (by simpa only [f.symm_apply_apply] using hlower)

/-- A simple-generator equivalence preserves reducedness of mapped words. -/
theorem isReduced_map_simple_equiv (f : W ≃* V) (index : S ≃ T)
    (hsimple : ∀ i, f (cs.simple i) = ds.simple (index i)) (word : List S) :
    ds.IsReduced (word.map index) ↔ cs.IsReduced word := by
  unfold IsReduced
  have hprod : f (cs.wordProd word) = ds.wordProd (word.map index) :=
    wordProd_map_of_simple cs ds f.toMonoidHom index hsimple word
  rw [← hprod,
    length_eq_of_simple_equiv cs ds f index hsimple, List.length_map]

/-- A simple-generator equivalence preserves the Bruhat orders. -/
theorem bruhatLE_simple_equiv (f : W ≃* V) (index : S ≃ T)
    (hsimple : ∀ i, f (cs.simple i) = ds.simple (index i)) (u w : W) :
    ds.BruhatLE (f u) (f w) ↔ cs.BruhatLE u w := by
  obtain ⟨word, hred, rfl⟩ := cs.exists_isReduced w
  have hmapred := (isReduced_map_simple_equiv cs ds f index hsimple word).mpr hred
  have hmap : ∀ l : List S, f (cs.wordProd l) = ds.wordProd (l.map index) :=
    fun l => wordProd_map_of_simple cs ds f.toMonoidHom index hsimple l
  rw [hmap,
    ds.bruhatLE_iff_exists_sublist_wordProd_eq hmapred,
    cs.bruhatLE_iff_exists_sublist_wordProd_eq hred]
  constructor
  · rintro ⟨sub, hsub, hprod⟩
    refine ⟨sub.map index.symm, ?_, ?_⟩
    · simpa [List.map_map, Function.comp_def] using hsub.map index.symm
    · apply f.injective
      rw [hmap]
      have hcancel : (sub.map index.symm).map index = sub := by simp
      rw [hcancel]
      exact hprod
  · rintro ⟨sub, hsub, hprod⟩
    refine ⟨sub.map index, hsub.map index, ?_⟩
    exact (hmap sub).symm.trans (congrArg f hprod)

end CoxeterSystem
