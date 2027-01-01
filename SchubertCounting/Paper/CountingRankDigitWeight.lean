module

public import Mathlib.RingTheory.LaurentSeries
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
# Weighted Laurent images of polynomials (for the weight-change bounds)

For weights `w : σ → ℤ` on the variables, a polynomial `P ∈ 𝕜[σ]` and an injective ring
homomorphism `ι : 𝕜[σ] → L` into a field, `wtMap ι w P ∈ L((π))` substitutes `π^{w_s} ι(X_s)`
for each variable `X_s`. In the proof of the weight-change bounds this is the effect of the costs on
an evaluation at generic matrices: the letter `U_i` at cost `a_i` becomes `π^{a_i} X_i`.

* `wtMap_monomial`: a monomial `c X^m` goes to `π^{w·m} ι(c X^m)`;
* `exists_order_wtMap`: for `P ≠ 0`, the order of `wtMap ι w P` is the least weight `w·m` over
  the monomials `m` of `P` (distinct groups cannot cancel); in particular `wtMap ι w P ≠ 0`;
* `abs_order_wtMap_sub_le`: if every monomial `m` of `P` satisfies `|w'·m - c (w·m)| ≤ B` with
  `c ≥ 0`, then `|ord wtMap ι w' P - c ord wtMap ι w P| ≤ B` (for every `α` the difference from
  `m` times the old weight has absolute value at most `ℓ r`, so the same holds for the minima);
* `wtLift`: the extension of `wtMap` to the fraction field.
-/

@[expose] public section

namespace Counting

namespace CostChange

open MvPolynomial Finset

variable {σ k L : Type*} [Field k] [Field L]

/-- The weight `w·m = ∑_s m_s w_s` of the monomial `X^m`. -/
def monoWt (w : σ → ℤ) (m : σ →₀ ℕ) : ℤ := m.sum fun s n => (n : ℤ) * w s

/-- The weighted Laurent image: `X_s ↦ π^{w_s} ι(X_s)` and constants `c ↦ ι(c)`. -/
noncomputable def wtMap (ι : MvPolynomial σ k →+* L) (w : σ → ℤ) :
    MvPolynomial σ k →+* LaurentSeries L :=
  eval₂Hom ((HahnSeries.C).comp (ι.comp MvPolynomial.C))
    fun s => HahnSeries.single (w s) (ι (X s))

/-- A finite product of monomials in `π`. -/
theorem prod_single_laurent {α : Type*} (S : Finset α) (e : α → ℤ) (x : α → L) :
    ∏ s ∈ S, (HahnSeries.single (e s) (x s) : LaurentSeries L) =
      HahnSeries.single (∑ s ∈ S, e s) (∏ s ∈ S, x s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha, ih, HahnSeries.single_mul_single]

/-- A monomial `c X^m` goes to `π^{w·m} ι(c X^m)`. -/
theorem wtMap_monomial (ι : MvPolynomial σ k →+* L) (w : σ → ℤ) (m : σ →₀ ℕ) (c : k) :
    wtMap ι w (monomial m c) = HahnSeries.single (monoWt w m) (ι (monomial m c)) := by
  classical
  rw [wtMap, coe_eval₂Hom, eval₂_monomial, monomial_eq, map_mul, Finsupp.prod, Finsupp.prod,
    map_prod]
  simp_rw [HahnSeries.single_pow, map_pow]
  rw [prod_single_laurent, RingHom.comp_apply, RingHom.comp_apply, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, monoWt, Finsupp.sum]
  congr 1

/-- The coefficient of `π^e` in `wtMap ι w P` is the image of the part of `P` of weight `e`. -/
theorem coeff_wtMap (ι : MvPolynomial σ k →+* L) (w : σ → ℤ) (P : MvPolynomial σ k) (e : ℤ) :
    (wtMap ι w P).coeff e =
      ι (∑ m ∈ P.support.filter (fun m => monoWt w m = e), monomial m (P.coeff m)) := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, HahnSeries.coeff_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [wtMap_monomial, HahnSeries.coeff_single]
  by_cases h : monoWt w m = e
  · simp [h]
  · simp [h, Ne.symm h]

/-- The part of weight `e` of a polynomial is nonzero if some monomial has weight `e`. -/
theorem filter_sum_ne_zero (w : σ → ℤ) {P : MvPolynomial σ k} {m₀ : σ →₀ ℕ}
    (hm : m₀ ∈ P.support) :
    (∑ m ∈ P.support.filter (fun m => monoWt w m = monoWt w m₀), monomial m (P.coeff m)) ≠ 0 := by
  classical
  intro h
  have hmem : m₀ ∈ P.support.filter (fun m => monoWt w m = monoWt w m₀) :=
    mem_filter.mpr ⟨hm, rfl⟩
  have : (∑ m ∈ P.support.filter (fun m => monoWt w m = monoWt w m₀),
      monomial m (P.coeff m)).coeff m₀ = 0 := by rw [h]; simp
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem m₀ hmem (fun b _ hb => by
    simp [coeff_monomial, Ne.symm hb]), coeff_monomial, ite_eq_left (rfl : m₀ = m₀)] at this
  exact (mem_support_iff.mp hm) this

/-- **No cancellation between weights**: for `P ≠ 0` the order of `wtMap ι w P` is the least
weight of a monomial of `P`. -/
theorem exists_order_wtMap {ι : MvPolynomial σ k →+* L} (hι : Function.Injective ι)
    (w : σ → ℤ) {P : MvPolynomial σ k} (hP : P ≠ 0) :
    wtMap ι w P ≠ 0 ∧ ∃ m₀ ∈ P.support, (wtMap ι w P).order = monoWt w m₀ ∧
      ∀ m ∈ P.support, monoWt w m₀ ≤ monoWt w m := by
  classical
  obtain ⟨m₀, hm₀, hmin⟩ := P.support.exists_min_image (monoWt w)
    (support_nonempty.mpr hP)
  have hc : (wtMap ι w P).coeff (monoWt w m₀) ≠ 0 := by
    rw [coeff_wtMap]
    exact fun h => filter_sum_ne_zero w hm₀ (hι (h.trans (map_zero ι).symm))
  have hne : wtMap ι w P ≠ 0 := fun h => hc (by rw [h, HahnSeries.coeff_zero])
  refine ⟨hne, m₀, hm₀, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ?_, hmin⟩
  by_contra hlt
  rw [not_le] at hlt
  have h0 : (wtMap ι w P).coeff (wtMap ι w P).order = 0 := by
    rw [coeff_wtMap, Finset.filter_false_of_mem (fun m hm h => absurd (hmin m hm)
      (by rw [h]; exact not_le.mpr hlt)), Finset.sum_empty, map_zero]
  exact hne (HahnSeries.coeff_order_eq_zero.mp h0)

/-- `wtMap ι w` is injective when `ι` is. -/
theorem wtMap_injective {ι : MvPolynomial σ k →+* L} (hι : Function.Injective ι) (w : σ → ℤ) :
    Function.Injective (wtMap ι w) :=
  (injective_iff_map_eq_zero _).mpr fun P hP => by
    by_contra h
    exact (exists_order_wtMap hι w h).1 hP

/-- Minima of two functions on a finite set that are close pointwise are close. -/
theorem abs_min_sub_le {α : Type*} {S : Finset α} {f g : α → ℤ} {c B : ℤ} (hc : 0 ≤ c)
    (h : ∀ x ∈ S, |g x - c * f x| ≤ B) {x₀ y₀ : α} (hx₀ : x₀ ∈ S)
    (hfx : ∀ x ∈ S, f x₀ ≤ f x) (hy₀ : y₀ ∈ S) (hgy : ∀ x ∈ S, g y₀ ≤ g x) :
    |g y₀ - c * f x₀| ≤ B := by
  have h1 := abs_le.mp (h x₀ hx₀)
  have h2 := abs_le.mp (h y₀ hy₀)
  have h3 := hgy x₀ hx₀
  have h4 : c * f x₀ ≤ c * f y₀ := mul_le_mul_of_nonneg_left (hfx y₀ hy₀) hc
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The orders at two weights.** If every monomial `m` of `P ≠ 0` satisfies
`|w'·m - c (w·m)| ≤ B` with `c ≥ 0`, then the orders satisfy the same bound. -/
theorem abs_order_wtMap_sub_le {ι : MvPolynomial σ k →+* L} (hι : Function.Injective ι)
    {w w' : σ → ℤ} {P : MvPolynomial σ k} (hP : P ≠ 0) {c B : ℤ} (hc : 0 ≤ c)
    (h : ∀ m ∈ P.support, |monoWt w' m - c * monoWt w m| ≤ B) :
    |(wtMap ι w' P).order - c * (wtMap ι w P).order| ≤ B := by
  obtain ⟨-, m₀, hm₀, ho, hmin⟩ := exists_order_wtMap hι w hP
  obtain ⟨-, m₁, hm₁, ho', hmin'⟩ := exists_order_wtMap hι w' hP
  rw [ho, ho']
  exact abs_min_sub_le hc h hm₀ hmin hm₁ hmin'

variable (σ k) in
/-- The extension of `wtMap` to the field of rational functions `𝕜(σ)`. -/
noncomputable def wtLift (w : σ → ℤ) :
    FractionRing (MvPolynomial σ k) →+* LaurentSeries (FractionRing (MvPolynomial σ k)) :=
  IsFractionRing.lift (wtMap_injective (IsFractionRing.injective (MvPolynomial σ k)
    (FractionRing (MvPolynomial σ k))) w)

/-- `wtLift` extends `wtMap`. -/
theorem wtLift_algebraMap (w : σ → ℤ) (P : MvPolynomial σ k) :
    wtLift σ k w (algebraMap _ _ P) = wtMap (algebraMap _ _) w P :=
  IsFractionRing.lift_algebraMap _ _

end CostChange

end Counting
