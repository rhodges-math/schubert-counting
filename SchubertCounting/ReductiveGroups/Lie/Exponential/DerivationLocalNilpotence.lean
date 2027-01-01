module

public import Mathlib.RingTheory.Derivation.Basic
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
# Derivation Local Nilpotence

The elements killed by some iterate of a derivation form a subalgebra.
This supplies local nilpotence from algebra generators without a triangular
coordinate choice. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

private theorem derivation_pow_apply_next (D : Derivation K A A) (m : ℕ) (a : A) :
    (D.toLinearMap ^ m) (D a) = (D.toLinearMap ^ (m + 1)) a := by
  rw [pow_succ]
  rfl

/-- A sufficient product bound; the slightly larger exponent avoids
subtracting one and includes zero exponents. -/
theorem derivation_pow_mul_eq_zero (D : Derivation K A A) {m n : ℕ} {a b : A}
    (ha : (D.toLinearMap ^ m) a = 0) (hb : (D.toLinearMap ^ n) b = 0) :
    (D.toLinearMap ^ (m + n)) (a * b) = 0 := by
  induction m generalizing n a b with
  | zero =>
    have ha' : a = 0 := ha
    simp [ha']
  | succ m ihm =>
    induction n generalizing a b with
    | zero =>
      have hb' : b = 0 := hb
      simp [hb']
    | succ n ihn =>
      have hDa : (D.toLinearMap ^ m) (D a) = 0 := by
        rw [derivation_pow_apply_next]
        exact ha
      have hDb : (D.toLinearMap ^ n) (D b) = 0 := by
        rw [derivation_pow_apply_next]
        exact hb
      have hab : (D.toLinearMap ^ (m + 1 + n)) (a * D b) = 0 := ihn ha hDb
      have hba : (D.toLinearMap ^ (m + (n + 1))) (D a * b) = 0 := ihm hDa hb
      rw [show m + 1 + (n + 1) = (m + 1 + n) + 1 by omega,
        ← derivation_pow_apply_next, D.leibniz]
      change (D.toLinearMap ^ (m + 1 + n)) (a * D b + b * D a) = 0
      rw [map_add, hab, mul_comm b (D a),
        show m + 1 + n = m + (n + 1) by omega, hba, add_zero]

/-- The elements locally killed by a derivation form a subalgebra. -/
def derivationNilpotentSubalgebra (D : Derivation K A A) : Subalgebra K A where
  carrier := {a | ∃ m : ℕ, (D.toLinearMap ^ m) a = 0}
  algebraMap_mem' := by
    intro r
    exact ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have ha : (D.toLinearMap ^ (m + n)) a = 0 := by
      rw [Nat.add_comm, pow_add, mul_apply_eq_comp, hm, map_zero]
    have hb : (D.toLinearMap ^ (m + n)) b = 0 := by
      rw [pow_add, mul_apply_eq_comp, hn, map_zero]
    rw [map_add, ha, hb, add_zero]
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, derivation_pow_mul_eq_zero D hm hn⟩

private theorem end_pow_apply_eq_zero_of_le
    {V : Type*} [AddCommGroup V] [Module K V]
    (f : Module.End K V) {m n : ℕ} {v : V}
    (h : (f ^ m) v = 0) (hmn : m ≤ n) : (f ^ n) v = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_comm, pow_add, mul_apply_eq_comp, h, map_zero]

/-- Pointwise local nilpotence becomes a uniform nilpotence exponent in
finite dimension. -/
theorem end_isNilpotent_of_locally_nilpotent
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (hf : ∀ v : V, ∃ m : ℕ, (f ^ m) v = 0) :
    IsNilpotent f := by
  classical
  let b := Module.finBasis K V
  choose n hn using fun i => hf (b i)
  refine ⟨∑ i, n i, ?_⟩
  apply b.ext
  intro i
  change (f ^ (∑ i, n i)) (b i) = 0
  exact end_pow_apply_eq_zero_of_le f (hn i)
    (Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i))

/-- Restricting a locally nilpotent operator to an invariant finite space
gives a nilpotent endomorphism of that space. -/
theorem DerivationLocalNilpotence.isNilpotent_of_locally_nilpotent
    {V : Type*} [AddCommGroup V] [Module K V]
    (f : Module.End K V) (W : Submodule K V) [FiniteDimensional K W]
    (hW : W ∈ f.invtSubmodule)
    (hf : ∀ v ∈ W, ∃ m : ℕ, (f ^ m) v = 0) :
    IsNilpotent (f.restrict hW) := by
  have hW' : ∀ v ∈ W, f v ∈ W := fun _ hv => hW hv
  change IsNilpotent (f.restrict hW')
  apply end_isNilpotent_of_locally_nilpotent
  intro v
  obtain ⟨m, hm⟩ := hf v v.property
  refine ⟨m, ?_⟩
  rw [Module.End.pow_restrict]
  apply Subtype.ext
  exact hm

end ReductiveGroups
