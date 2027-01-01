module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.DerivationMap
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
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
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
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.SModEq.Pow
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Mathlib.RingTheory.Finiteness.Bilinear
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nakayama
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
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.TypeStar
public import TauCeti.Algebra.DualNumber.Convolution
public import TauCeti.Data.Fin.SuccAbove
public import TauCeti.Data.Fin.Tuple.Basic
public import TauCeti.LinearAlgebra.Submodule.Quotient
public import TauCeti.RingTheory.Ideal.Extended
public import TauCeti.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Ideal.Span.Pair
public import TauCeti.RingTheory.Regular.Pair

/-!
# Tangent Convolution Powers

Convolution powers of a tangent derivation and their binomial Leibniz rule. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups
open WithConv TensorProduct
open TauCeti

variable {K B : Type*} [Field K] [CharZero K] [CommRing B] [HopfAlgebra K B]

/-- The scalar value of the `n`th convolution power of the linear map underlying
a tangent derivation. -/
def tangentConvolutionPower
    (d : Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K))
    (n : ℕ) (b : B) : K :=
  (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K B K)
    (((toConv (d : B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K)) ^ n).ofConv b)

omit [CharZero K] in
/-- The equality is

```lean
tangentConvolutionPower d 0 b = Coalgebra.counit b
```
-/
@[simp] theorem tangentConvolutionPower_zero
    (d : Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K)) (b : B) :
    tangentConvolutionPower d 0 b = Coalgebra.counit b := by
  simp only [tangentConvolutionPower, pow_zero, LinearMap.convOne_apply]
  change (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K B K)
    (algebraMap K (TauCeti.Bialgebra.CounitAlgebra K B K) (Coalgebra.counit b)) = _
  simpa using (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_apply K B K
    ((algebraMap K (TauCeti.Bialgebra.CounitAlgebra K B K)) (Coalgebra.counit b)))

omit [CharZero K] in
/-- The equality is

```lean
tangentConvolutionPower d 1 b =
      (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K B K) (d b)
```
-/
@[simp] theorem tangentConvolutionPower_one
    (d : Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K)) (b : B) :
    tangentConvolutionPower d 1 b =
      (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K B K) (d b) := by
  simp only [tangentConvolutionPower, pow_one]
  rfl

omit [CharZero K] in
private theorem tangentConvPower_comp_mul
    (d : Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K)) (n : ℕ) :
    toConv ((((toConv (d : B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K)) ^ n).ofConv) ∘ₗ
      LinearMap.mul' K B) =
      (WithConv.mulTensor (1 : WithConv (B →ₗ[K]
        TauCeti.Bialgebra.CounitAlgebra K B K))
          (toConv (d : B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K)) +
        WithConv.mulTensor
          (toConv (d : B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K))
          (1 : WithConv (B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K))) ^ n := by
  let f := toConv (d : B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K)
  let q := WithConv.mulTensor
      (1 : WithConv (B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K)) f +
    WithConv.mulTensor f
      (1 : WithConv (B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K))
  change toConv (((f ^ n).ofConv) ∘ₗ LinearMap.mul' K B) = q ^ n
  induction n with
  | zero =>
      apply WithConv.ofConv_injective
      apply TensorProduct.ext'
      intro a b
      simp [f, q, LinearMap.convOne_apply, mul_comm]
      rfl
  | succ n ih =>
      have h := LinearMap.convMul_comp_coalgHom_distrib
        (f ^ n) f (Bialgebra.mulCoalgHom K B)
      rw [show (Bialgebra.mulCoalgHom K B).toLinearMap =
        LinearMap.mul' K B from rfl] at h
      rw [pow_succ, h, WithConv.toConv_ofConv,
        Derivation.toConv_coe_comp_mul', ih, pow_succ]

omit [CharZero K] in
private theorem mulTensor_one_one :
    WithConv.mulTensor
      (1 : WithConv (B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K))
      (1 : WithConv (B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K)) = 1 := by
  apply WithConv.ofConv_injective
  apply TensorProduct.ext'
  intro a b
  simp [LinearMap.convOne_apply, mul_comm]
  rfl

omit [CharZero K] in
private theorem mulTensor_one_pow
    (f : WithConv (B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K)) (n : ℕ) :
    (WithConv.mulTensor
      (1 : WithConv (B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K)) f) ^ n =
      WithConv.mulTensor
        (1 : WithConv (B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K)) (f ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, WithConv.mulTensor_convMul,
        one_mul, pow_succ]

omit [CharZero K] in
private theorem mulTensor_pow_one
    (f : WithConv (B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K)) (n : ℕ) :
    (WithConv.mulTensor f
      (1 : WithConv (B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K))) ^ n =
      WithConv.mulTensor (f ^ n)
        (1 : WithConv (B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, WithConv.mulTensor_convMul,
        one_mul, pow_succ]

omit [CharZero K] in
private theorem tangentConvPower_comp_mul_binomial
    (d : Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K)) (n : ℕ) :
    toConv ((((toConv (d : B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K)) ^ n).ofConv) ∘ₗ
      LinearMap.mul' K B) =
      ∑ k ∈ Finset.range (n + 1),
        WithConv.mulTensor
          ((toConv (d : B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K)) ^ k)
          ((toConv (d : B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K)) ^ (n - k)) *
            (n.choose k : WithConv (B ⊗[K] B →ₗ[K]
              TauCeti.Bialgebra.CounitAlgebra K B K)) := by
  let f := toConv (d : B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K)
  let p := WithConv.mulTensor f
    (1 : WithConv (B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K))
  let q := WithConv.mulTensor
    (1 : WithConv (B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K)) f
  have hpq : Commute p q := by
    change p * q = q * p
    simp [p, q, WithConv.mulTensor_convMul]
  rw [tangentConvPower_comp_mul, show _ = p + q from add_comm _ _,
    hpq.add_pow]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mulTensor_pow_one, mulTensor_one_pow,
    WithConv.mulTensor_convMul, one_mul, mul_one]

omit [CharZero K] in
private theorem tangentPower_scalar
    (d : Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K))
    (n : ℕ) (b : B) :
    tangentConvolutionPower d n b =
      ((toConv ((TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K B K).toLinearMap ∘ₗ
        (d : B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K))) ^ n).ofConv b := by
  let e := TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K B K
  let f := toConv (d : B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K)
  let g := toConv (e.toLinearMap ∘ₗ f.ofConv)
  have h (m : ℕ) : e.toLinearMap ∘ₗ (f ^ m).ofConv = (g ^ m).ofConv := by
    induction m with
    | zero =>
        ext b
        simp only [pow_zero, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.convOne_apply]
        simpa using (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_apply K B K
          ((algebraMap K (TauCeti.Bialgebra.CounitAlgebra K B K))
            (Coalgebra.counit b)))
    | succ m ih =>
        rw [pow_succ, pow_succ]
        have hh := LinearMap.algHom_comp_convMul_distrib e.toAlgHom (f ^ m) f
        have he : e.toAlgHom.toLinearMap = e.toLinearMap := rfl
        rw [he] at hh
        exact hh.trans (by rw [← WithConv.toConv_ofConv (g ^ m), ← ih])
  unfold tangentConvolutionPower
  exact congrArg (fun q : B →ₗ[K] K => q b) (h n)

omit [CharZero K] in
private theorem convPower_comp_bialgHom
    {A : Type*} [CommRing A] [HopfAlgebra K A]
    (ρ : A →ₐc[K] B)
    (f : WithConv (B →ₗ[K] K))
    (n : ℕ) :
    (f ^ n).ofConv ∘ₗ ρ.toCoalgHom.toLinearMap =
      (toConv (f.ofConv ∘ₗ ρ.toCoalgHom.toLinearMap) ^ n).ofConv := by
  induction n with
  | zero =>
      ext a
      simp only [pow_zero, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.convOne_apply]
      exact congrArg (algebraMap K K)
        (CoalgHomClass.counit_comp_apply ρ a)
  | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (LinearMap.convMul_comp_coalgHom_distrib
        (f ^ n) f ρ.toCoalgHom).trans (by rw [ih])

omit [CharZero K] in
/-- Convolution powers of tangents commute with precomposition by the
bialgebra morphism. -/
theorem tangentConvolutionPower_comp
    {A : Type*} [CommRing A] [HopfAlgebra K A]
    (ρ : A →ₐc[K] B)
    (d : Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K))
    (n : ℕ) (a : A) :
    tangentConvolutionPower (TauCeti.derivationComp (B := K) ρ d) n a =
      tangentConvolutionPower d n (ρ a) := by
  let eA := TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K A K
  let eB := TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K B K
  let f := toConv (eB.toLinearMap ∘ₗ
    (d : B →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K B K))
  have hbase :
      toConv (eA.toLinearMap ∘ₗ
        ((TauCeti.derivationComp (B := K) ρ d :
          Derivation K A (TauCeti.Bialgebra.CounitAlgebra K A K)) :
            A →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K A K)) =
      toConv (f.ofConv ∘ₗ ρ.toCoalgHom.toLinearMap) := by
    apply WithConv.toConv_injective
    ext a
    change eA (TauCeti.derivationComp (B := K) ρ d a) = eB (d (ρ a))
    exact TauCeti.algEquivSelf_derivationComp_apply ρ d a
  rw [tangentPower_scalar, tangentPower_scalar]
  rw [hbase]
  exact (congrArg (fun g : A →ₗ[K] K => g a)
    (convPower_comp_bialgHom ρ f n)).symm

omit [CharZero K] in
private theorem convMul_natCast
    (q : WithConv (B ⊗[K] B →ₗ[K]
      TauCeti.Bialgebra.CounitAlgebra K B K)) (m : ℕ) :
    q * (m : WithConv (B ⊗[K] B →ₗ[K]
      TauCeti.Bialgebra.CounitAlgebra K B K)) = m • q := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.cast_succ, mul_add, mul_one, ih, succ_nsmul]

end ReductiveGroups
