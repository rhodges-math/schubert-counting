module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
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
import all TauCeti.Algebra.AlgebraicGroup.Tangent.Basic
import all TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map

/-!
# Surjective Tangent Descent

A tangent descends to a closed subgroup exactly when it annihilates
that subgroup's coordinate ideal. Both the subgroup coordinate algebra and its
tangent differential come from the same Hopf quotient. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

variable {K A B : Type*} [Field K]
  [CommRing A] [HopfAlgebra K A] [CommRing B] [HopfAlgebra K B]

/-- A counit-valued tangent killing the kernel of `ρ` takes equal values on elements with
equal images under `ρ`. -/
theorem tangent_eq_of_image_eq
    (ρ : A →ₐc[K] B)
    (d : Derivation K A (TauCeti.Bialgebra.CounitAlgebra K A K))
    (hd : ∀ a, ρ a = 0 → d a = 0) {a b : A} (h : ρ a = ρ b) :
    d a = d b := by
  have hz := hd (a - b) (by simp [h])
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz)

/-- Descent of a counit-valued tangent along a surjective coordinate map. -/
def surjectiveTangentDescend
    (ρ : A →ₐc[K] B) (hρ : Function.Surjective ρ)
    (d : Derivation K A (TauCeti.Bialgebra.CounitAlgebra K A K))
    (hd : ∀ a, ρ a = 0 → d a = 0) :
    Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K) := by
  let eA := TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K A K
  let eB := TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K B K
  let D : A →ₗ[K] K := eA.toLinearMap.comp d.toLinearMap
  let s := Function.surjInv hρ
  have hs (b : B) : ρ (s b) = b := Function.rightInverse_surjInv hρ b
  have hD {a b : A} (h : ρ a = ρ b) : D a = D b :=
    congrArg eA (tangent_eq_of_image_eq ρ d hd h)
  have hDl (a b : A) : D (a * b) =
      Coalgebra.counit (R := K) a * D b + Coalgebra.counit (R := K) b * D a := by
    change eA (d (a * b)) = _
    rw [d.leibniz, map_add]
    exact congrArg₂ HAdd.hAdd
      (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul K A K a (d b))
      (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul K A K b (d a))
  have hcounit (a : A) : Coalgebra.counit (R := K) a =
      Coalgebra.counit (R := K) (ρ a) :=
    (DFunLike.congr_fun (BialgHom.counitAlgHom_comp ρ) a).symm
  refine
    { toFun := fun b => eB.symm (D (s b))
      map_add' := ?_
      map_smul' := ?_
      map_one_eq_zero' := ?_
      leibniz' := ?_ }
  · intro b c
    rw [hD (a := s (b + c)) (b := s b + s c) (by simp only [map_add, hs]),
      map_add, map_add]
  · intro r b
    rw [hD (a := s (r • b)) (b := r • s b) (by simp only [map_smul, hs]),
      D.map_smul, map_smul]
    rfl
  · change eB.symm (D (s 1)) = 0
    rw [hD (a := s 1) (b := 1) (by simp only [map_one, hs])]
    change eB.symm (eA (d 1)) = 0
    rw [d.map_one_eq_zero, map_zero, map_zero]
  · intro b c
    change eB.symm (D (s (b * c))) =
      b • eB.symm (D (s c)) + c • eB.symm (D (s b))
    apply eB.injective
    rw [AlgEquiv.apply_symm_apply, map_add,
      TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul,
      TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rw [hD (a := s (b * c)) (b := s b * s c) (by simp only [map_mul, hs]), hDl]
    simp only [hcounit, hs]
    rfl

/-- Pulling the descended tangent back gives precisely the original tangent. -/
theorem surjectiveTangentDescend_comp
    (ρ : A →ₐc[K] B) (hρ : Function.Surjective ρ)
    (d : Derivation K A (TauCeti.Bialgebra.CounitAlgebra K A K))
    (hd : ∀ a, ρ a = 0 → d a = 0) :
    TauCeti.derivationComp (B := K) ρ
      (surjectiveTangentDescend ρ hρ d hd) = d := by
  ext a
  apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K A K).injective
  rw [TauCeti.algEquivSelf_derivationComp_apply]
  change (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K A K)
    (d (Function.surjInv hρ (ρ a))) = _
  rw [tangent_eq_of_image_eq ρ d hd (Function.rightInverse_surjInv hρ (ρ a))]

/-- Exact description of the tangent image of a closed subgroup. -/
theorem tangent_mem_range_iff_kills_kernel
    (ρ : A →ₐc[K] B) (hρ : Function.Surjective ρ)
    (d : Derivation K A (TauCeti.Bialgebra.CounitAlgebra K A K)) :
    d ∈ (TauCeti.derivationCompLieHom (B := K) ρ).range ↔
      ∀ a, ρ a = 0 → d a = 0 := by
  constructor
  · rintro ⟨e, rfl⟩ a ha
    change TauCeti.derivationComp (B := K) ρ e a = 0
    apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K A K).injective
    rw [map_zero, TauCeti.algEquivSelf_derivationComp_apply]
    change (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K B K) (e (ρ a)) = 0
    rw [ha, map_zero, map_zero]
  · intro hd
    exact ⟨surjectiveTangentDescend ρ hρ d hd,
      surjectiveTangentDescend_comp ρ hρ d hd⟩

end ReductiveGroups
