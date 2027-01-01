module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Regular.LinearMap
public import Mathlib.RingTheory.Regular.RegularSequence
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
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Bilinear
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-! # A regular generator by prime avoidance over an infinite field -/

@[expose] public section

namespace Counting

open Polynomial RingTheory.Sequence
open scoped Polynomial

variable {R : Type*} [CommRing R]

private noncomputable def generatorPolynomial : List R → R[X]
  | [] => 0
  | r :: rs => C r + X * generatorPolynomial rs

private theorem map_generatorPolynomial {S : Type*} [CommRing S] (f : R →+* S)
    (rs : List R) : (generatorPolynomial rs).map f = generatorPolynomial (rs.map f) := by
  induction rs with
  | nil => simp [generatorPolynomial]
  | cons r rs ih => simp [generatorPolynomial, ih]

private theorem generatorPolynomial_nonzero [IsDomain R] {rs : List R}
    (h : ∃ r ∈ rs, r ≠ 0) : generatorPolynomial rs ≠ 0 := by
  induction rs with
  | nil => simp at h
  | cons r rs ih =>
    intro hP
    have hr := congrArg (fun f : R[X] => f.coeff 0) hP
    have hz : r = 0 := by simpa [generatorPolynomial] using hr
    obtain ⟨a, ha, han⟩ := h
    have ha' : a ∈ rs := (List.mem_cons.mp ha).resolve_left (fun h => han (h.trans hz))
    have hTail : X * generatorPolynomial rs = 0 := by simpa [generatorPolynomial, hz] using hP
    exact ih ⟨a, ha', han⟩ ((mul_eq_zero.mp hTail).resolve_left X_ne_zero)

private theorem eval_generatorPolynomial_mem (x : R) (rs : List R) :
    (generatorPolynomial rs).eval x ∈ Ideal.ofList rs := by
  induction rs with
  | nil => simp [generatorPolynomial]
  | cons r rs ih =>
    have hr : r ∈ Ideal.ofList (r :: rs) := Ideal.subset_span (List.mem_cons_self ..)
    have hi : Ideal.ofList rs ≤ Ideal.ofList (r :: rs) :=
      Ideal.span_mono (fun _ h => List.mem_cons_of_mem _ h)
    simpa only [generatorPolynomial, eval_add, eval_C, eval_mul, eval_X] using
      Ideal.add_mem _ hr (Ideal.mul_mem_left _ _ (hi ih))

variable [IsNoetherianRing R]
variable {M : Type*}
  [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- If no associated prime contains all generators, the first generator can be
made regular by adding an element of the ideal generated by the other generators. -/
theorem exists_regular_generator_mod_tail (k : Type*) [Field k] [Infinite k] [Algebra k R] (r : R)
    (rs : List R)
    (hAvoid : ∀ p ∈ associatedPrimes R M, ∃ x ∈ r :: rs, x ∉ p) :
    ∃ g : R, g - r ∈ Ideal.ofList rs ∧ IsSMulRegular M g := by
  classical
  let P := generatorPolynomial (r :: rs)
  let bad (p : Ideal R) := {t : k | (P.map (Ideal.Quotient.mk p)).IsRoot
    (Ideal.Quotient.mk p (algebraMap k R t))}
  have hBad (p : Ideal R) (hp : p ∈ associatedPrimes R M) : (bad p).Finite := by
    let _ : p.IsPrime := hp.isPrime
    let φ := (Ideal.Quotient.mk p).comp (algebraMap k R)
    have hn : P.map (Ideal.Quotient.mk p) ≠ 0 := by
      change (generatorPolynomial (r :: rs)).map (Ideal.Quotient.mk p) ≠ 0
      rw [map_generatorPolynomial]
      apply generatorPolynomial_nonzero
      obtain ⟨x, hx, hxp⟩ := hAvoid p hp
      exact ⟨Ideal.Quotient.mk p x, List.mem_map.mpr ⟨x, hx, rfl⟩,
        fun h => hxp (Ideal.Quotient.eq_zero_iff_mem.mp h)⟩
    exact (Polynomial.finite_setOfPred_isRoot hn).preimage φ.injective.injOn
  obtain ⟨t, -, ht⟩ :=
    Set.infinite_univ.exists_notMem_finite ((associatedPrimes.finite R M).biUnion hBad)
  let g := P.eval (algebraMap k R t)
  have hg (p : Ideal R) (hp : p ∈ associatedPrimes R M) : g ∉ p := by
    intro h
    apply ht
    refine Set.mem_iUnion₂.mpr ⟨p, hp, ?_⟩
    change (P.map (Ideal.Quotient.mk p)).eval (Ideal.Quotient.mk p (algebraMap k R t)) = 0
    rw [eval_map, eval₂_at_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  refine ⟨g, ?_, ?_⟩
  · change (C r + X * generatorPolynomial rs).eval (algebraMap k R t) - r ∈ Ideal.ofList rs
    rw [eval_add, eval_C, eval_mul, eval_X, add_sub_cancel_left]
    exact Ideal.mul_mem_left _ _ (eval_generatorPolynomial_mem _ rs)
  · change g ∈ {x : R | IsSMulRegular M x}
    by_contra hg'
    have hb : g ∈ ({x : R | IsSMulRegular M x} : Set R)ᶜ := hg'
    rw [← biUnion_associatedPrimes_eq_compl_regular R M] at hb
    obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.mp hb
    exact hg p hp hx

end Counting
