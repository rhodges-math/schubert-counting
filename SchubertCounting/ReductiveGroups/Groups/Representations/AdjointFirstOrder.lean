module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Naturality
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
public import Mathlib.RingTheory.Congruence.Hom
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
import all TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint

/-!
# Adjoint First Order

The first-order coefficient of adjoint conjugation by a
dual-number tangent point is the tangent Lie bracket. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups
open WithConv

variable {K B : Type*} [Field K] [CommRing B] [HopfAlgebra K B]

private abbrev C := TauCeti.Bialgebra.CounitAlgebra K B K

/-- The dual-number point of the affine group with coordinate Hopf algebra `B` attached to a tangent
vector `h` at the identity; it has first component the counit and `ε`-component `h`. -/
def tangentDualPoint (h : Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K)) :
    WithConv (B →ₐ[K] DualNumber (TauCeti.Bialgebra.CounitAlgebra K B K)) :=
  (TauCeti.derivationMulEquivTangentKer K B K (Multiplicative.ofAdd h)).val

private def scalarInclusion :
    K →ₐ[K] DualNumber (C (K := K) (B := B)) :=
  Algebra.ofId K _

/-- The tangent vector `d`, regarded as a derivation with values in the dual numbers `K[ε]` via the
scalar inclusion `K → K[ε]`. -/
@[no_expose]
def baseDualDerivation (d : Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K)) :
    Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B
      (DualNumber (TauCeti.Bialgebra.CounitAlgebra K B K))) :=
  Derivation.mapValue (scalarInclusion (K := K) (B := B)) d

/-- The adjoint action of the dual-number point `tangentDualPoint h` on the tangent vector `d`,
viewed with values in the dual numbers `K[ε]`. -/
def tangentDualAdjoint (h d : Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K)) :
    Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B
      (DualNumber (TauCeti.Bialgebra.CounitAlgebra K B K))) :=
  Derivation.adDerivation (DualNumber (TauCeti.Bialgebra.CounitAlgebra K B K))
    (tangentDualPoint h) (baseDualDerivation d)

private theorem tangentDualPoint_inv (h : Derivation K B (C (K := K) (B := B))) :
    (tangentDualPoint h)⁻¹ = tangentDualPoint (-h) := by
  simp [tangentDualPoint]

/-- The equality is

```lean
TrivSqZeroExt.fst ((tangentDualPoint h).ofConv a) =
      algebraMap B (TauCeti.Bialgebra.CounitAlgebra K B K) a
```
-/
theorem tangentDualPoint_fst (h : Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K))
    (a : B) :
    TrivSqZeroExt.fst ((tangentDualPoint h).ofConv a) =
      algebraMap B (TauCeti.Bialgebra.CounitAlgebra K B K) a := by
  exact TauCeti.derivationMulEquivTangentKer_apply_fst
    (Multiplicative.ofAdd h) a

/-- The equality is

```lean
TrivSqZeroExt.snd ((tangentDualPoint h).ofConv a) = h a
```
-/
theorem tangentDualPoint_snd (h : Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K))
    (a : B) :
    TrivSqZeroExt.snd ((tangentDualPoint h).ofConv a) = h a := by
  exact TauCeti.derivationMulEquivTangentKer_apply_snd
    (Multiplicative.ofAdd h) a

private theorem baseDualDerivation_fst (d : Derivation K B (C (K := K) (B := B)))
    (a : B) : TrivSqZeroExt.fst (baseDualDerivation d a) = d a := by
  change TrivSqZeroExt.fst
    (Derivation.mapValue (scalarInclusion (K := K) (B := B)) d a) = d a
  rw [Derivation.mapValue_apply]
  change TrivSqZeroExt.fst (TrivSqZeroExt.inl (d a)) = d a
  simp

private theorem baseDualDerivation_snd (d : Derivation K B (C (K := K) (B := B)))
    (a : B) : TrivSqZeroExt.snd (baseDualDerivation d a) = 0 := by
  change TrivSqZeroExt.snd
    (Derivation.mapValue (scalarInclusion (K := K) (B := B)) d a) = 0
  rw [Derivation.mapValue_apply]
  change TrivSqZeroExt.snd (TrivSqZeroExt.inl (d a)) = 0
  simp

private def convFst (f : WithConv (B →ₗ[K] DualNumber (C (K := K) (B := B)))) :
    WithConv (B →ₗ[K] (C (K := K) (B := B))) :=
  toConv ((TrivSqZeroExt.fstHom K _ _).toLinearMap.comp f.ofConv)

private def convSnd (f : WithConv (B →ₗ[K] DualNumber (C (K := K) (B := B)))) :
    WithConv (B →ₗ[K] (C (K := K) (B := B))) :=
  toConv ((TrivSqZeroExt.sndHom _ _).restrictScalars K |>.comp f.ofConv)

private theorem convFst_mul
    (f g : WithConv (B →ₗ[K] DualNumber (C (K := K) (B := B)))) :
    convFst (f * g) = convFst f * convFst g := by
  exact congrArg toConv
    (LinearMap.algHom_comp_convMul_distrib (TrivSqZeroExt.fstHom K _ _) f g)

private theorem convSnd_mul
    (f g : WithConv (B →ₗ[K] DualNumber (C (K := K) (B := B)))) :
    convSnd (f * g) = convFst f * convSnd g + convSnd f * convFst g := by
  exact congrArg toConv (WithConv.snd_comp_convMul f g)

private theorem convFst_point (h : Derivation K B (C (K := K) (B := B))) :
    convFst (toConv (tangentDualPoint h).ofConv.toLinearMap) = 1 := by
  ext a
  exact tangentDualPoint_fst h a

private theorem convSnd_point (h : Derivation K B (C (K := K) (B := B))) :
    convSnd (toConv (tangentDualPoint h).ofConv.toLinearMap) =
      toConv (↑h : B →ₗ[K] C (K := K) (B := B)) := by
  ext a
  exact tangentDualPoint_snd h a

private theorem convFst_base (d : Derivation K B (C (K := K) (B := B))) :
    convFst (toConv (baseDualDerivation d).toLinearMap) =
      toConv (↑d : B →ₗ[K] C (K := K) (B := B)) := by
  ext a
  exact baseDualDerivation_fst d a

private theorem convSnd_base (d : Derivation K B (C (K := K) (B := B))) :
    convSnd (toConv (baseDualDerivation d).toLinearMap) = 0 := by
  ext a
  exact baseDualDerivation_snd d a

private theorem convFst_invpoint (h : Derivation K B (C (K := K) (B := B))) :
    convFst (toConv ((tangentDualPoint h)⁻¹).ofConv.toLinearMap) = 1 := by
  rw [tangentDualPoint_inv]
  exact convFst_point (-h)

private theorem convSnd_invpoint (h : Derivation K B (C (K := K) (B := B))) :
    convSnd (toConv ((tangentDualPoint h)⁻¹).ofConv.toLinearMap) =
      -toConv (↑h : B →ₗ[K] C (K := K) (B := B)) := by
  rw [tangentDualPoint_inv, convSnd_point]
  rfl

/-- The first-order coefficient of adjoint conjugation by the
dual-number point associated to `h` is the tangent Lie bracket. -/
theorem tangentDualAdjoint_snd
    (h d : Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K)) (a : B) :
    TrivSqZeroExt.snd (tangentDualAdjoint h d a) = ⁅h, d⁆ a := by
  let H : WithConv (B →ₗ[K] DualNumber (C (K := K) (B := B))) :=
    toConv (tangentDualPoint h).ofConv.toLinearMap
  let D : WithConv (B →ₗ[K] DualNumber (C (K := K) (B := B))) :=
    toConv (baseDualDerivation d).toLinearMap
  let I : WithConv (B →ₗ[K] DualNumber (C (K := K) (B := B))) :=
    toConv ((tangentDualPoint h)⁻¹).ofConv.toLinearMap
  let hc : WithConv (B →ₗ[K] C (K := K) (B := B)) := toConv (↑h)
  let dc : WithConv (B →ₗ[K] C (K := K) (B := B)) := toConv (↑d)
  have heq : convSnd (H * D * I) = hc * dc - dc * hc := by
    rw [convSnd_mul, convFst_mul, convSnd_mul]
    rw [show convFst H = 1 from convFst_point h,
      show convSnd H = hc from convSnd_point h,
      show convFst D = dc from convFst_base d,
      show convSnd D = 0 from convSnd_base d,
      show convFst I = 1 from convFst_invpoint h,
      show convSnd I = -hc from convSnd_invpoint h]
    simp only [one_mul, mul_one, zero_add, mul_zero]
    have hneg : dc * -hc = -(dc * hc) := mul_neg dc hc
    rw [hneg]
    abel
  have hbracket : (hc * dc - dc * hc).ofConv a = ⁅h,d⁆ a := by
    have hh := Derivation.coe_bracket h d
    have ha := DFunLike.congr_fun hh a
    change (hc * dc).ofConv a - (dc * hc).ofConv a = ⁅h,d⁆ a
    exact ha.symm
  rw [← hbracket, ← heq]
  change TrivSqZeroExt.snd ((H * D * I).ofConv a) =
    (convSnd (H * D * I)).ofConv a
  rfl

end ReductiveGroups
