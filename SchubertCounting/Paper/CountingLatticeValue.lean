module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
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
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Group.Subgroup
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Hom.Units
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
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
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.MvPowerSeries.LexOrder
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.MoveAdd
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.UniformSpace.CompleteSeparated
public import Mathlib.Topology.WithTopology

/-!
# Orders of Laurent series for the product bounds

* `lsMap f`: a ring map `A → B` applied to the coefficients of Laurent series.
* `eval_single_coeff`: substituting `π^{κ_i}` for the variables of an integer polynomial, the
  coefficient at `π^u` is the sum of the coefficients of the monomials of cost `u`.
-/

@[expose] public section

namespace Counting

open HahnSeries MvPolynomial

section Map

variable {A B : Type*} [CommRing A] [CommRing B]

/-- A ring map applied to the coefficients of Laurent series. -/
noncomputable def lsMap (f : A →+* B) : LaurentSeries A →+* LaurentSeries B where
  toFun x := x.map f.toZeroHom
  map_zero' := HahnSeries.map_zero f.toZeroHom
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

/-- The coefficients of `lsMap f x` are the images of those of `x`. -/
theorem lsMap_coeff (f : A →+* B) (x : LaurentSeries A) (u : ℤ) :
    (lsMap f x).coeff u = f (x.coeff u) := rfl

/-- `lsMap f` sends a monomial to a monomial. -/
theorem lsMap_single (f : A →+* B) (u : ℤ) (c : A) :
    lsMap f (single u c) = single u (f c) :=
  HahnSeries.map_single f.toZeroHom

/-- `lsMap f` sends constants to constants. -/
theorem lsMap_C (f : A →+* B) (c : A) : lsMap f (HahnSeries.C c) = HahnSeries.C (f c) := by
  rw [HahnSeries.C_apply, HahnSeries.C_apply, lsMap_single]

end Map

section Val

variable {S : Type*} [CommRing S] {Γ₀ : Type*} [LinearOrderedAddCommMonoidWithTop Γ₀]
  (v : AddValuation S Γ₀)

/-- Natural numbers have nonnegative value. -/
theorem val_natCast_nonneg (k : ℕ) : 0 ≤ v (k : S) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    exact le_trans (le_min ih (by rw [v.map_one])) (v.map_add _ _)

private theorem val_intCast_nonneg (k : ℤ) : 0 ≤ v (k : S) := by
  cases k with
  | ofNat k => simpa using val_natCast_nonneg v k
  | negSucc k =>
    rw [Int.cast_negSucc, v.map_neg]
    exact_mod_cast val_natCast_nonneg v (k + 1)

/-- The value of a finite product is the sum of the values. -/
theorem val_prod {ι : Type*} (s : Finset ι) (f : ι → S) : v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, v.map_mul, ih]

end Val

section Laurent

variable {B : Type*} [CommRing B]

/-- A product of powers of monomials is the monomial of the weighted sum of exponents. -/
theorem prod_single_pow {σ : Type*} (κ : σ → ℤ) (m : σ →₀ ℕ) (s : Finset σ) :
    ∏ i ∈ s, single (κ i) (1 : B) ^ m i = single (∑ i ∈ s, m i • κ i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, single_pow, single_mul_single, one_pow,
      one_mul]

/-- **Substituting `π^{κ_i}`**: the coefficient at `π^u` collects the monomials of cost `u`. -/
theorem eval_single_coeff {σ : Type*} [Fintype σ] (κ : σ → ℤ) (P : MvPolynomial σ ℤ) (u : ℤ) :
    (eval₂ (Int.castRingHom (LaurentSeries B)) (fun i => single (κ i) (1 : B)) P).coeff u =
      ∑ m ∈ P.support, if ∑ i, m i • κ i = u then ((P.coeff m : ℤ) : B) else 0 := by
  rw [eval₂_eq', HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [prod_single_pow, eq_intCast, ← map_intCast (HahnSeries.C (Γ := ℤ) (R := B)),
    HahnSeries.C_apply,
    single_mul_single, zero_add, mul_one, coeff_single]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

end Laurent

end Counting
