module

public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.AdjointAction.Derivation
public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.Algebra.Algebra.Rat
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
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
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
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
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
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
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
# Sl 2 Adjoint Reflection

The adjoint Weyl-word calculation on an `sl₂` triple. -/

@[expose] public section

noncomputable section

namespace ReductiveGroups

open LieAlgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

/-- The Lie algebra automorphism `exp (ad x)` of `L`, for an element `x` with nilpotent adjoint
action, over a field of characteristic zero. -/
def nilpotentAdjointExponential (x : L) (hn : IsNilpotent (ad K L x)) : L ≃ₗ⁅K⁆ L := by
  letI : Module ℚ L := Module.compHom L (algebraMap ℚ K)
  letI : Module ℚ (Module.End K L) :=
    Module.compHom (Module.End K L) (algebraMap ℚ K)
  letI : LieAlgebra ℚ L :=
    { lie_smul := by
        intro q a b
        exact LieAlgebra.lie_smul (R := K) (algebraMap ℚ K q) a b }
  have hd : IsNilpotent ((LieDerivation.ad K L x).toLinearMap) := by
    convert hn using 1
    ext y
    simp
  exact LieDerivation.exp (LieDerivation.ad K L x) hd

/-- A vector killed by the second bracket has a linear adjoint exponential. -/
theorem exp_ad_apply_of_sq_zero (x y : L)
    (hn : IsNilpotent (ad K L x))
    (hsq : ⁅x, ⁅x, y⁆⁆ = 0) :
    nilpotentAdjointExponential x hn y = y + ⁅x, y⁆ := by
  let : Module ℚ L := Module.compHom L (algebraMap ℚ K)
  let : Module ℚ (Module.End K L) :=
    Module.compHom (Module.End K L) (algebraMap ℚ K)
  have hp : ((ad K L x) ^ 2) y = 0 := by
    simpa [pow_apply_eq_iterate] using hsq
  unfold nilpotentAdjointExponential
  simp only [LieDerivation.exp_map_apply]
  have heq : ((LieDerivation.ad K L x).toLinearMap) = ad K L x := by
    ext z
    simp
  rw [heq]
  have hps : ((ad K L x) ^ 2) • y = 0 := by
    simpa only [Module.End.smul_def] using hp
  have hexp := IsNilpotent.exp_smul_eq_sum hps hn
  simp only [Module.End.smul_def] at hexp
  simpa [Finset.sum_range_succ, Module.End.smul_def] using hexp

/-- A vector killed by the third bracket has a quadratic adjoint exponential. -/
theorem exp_ad_apply_of_cube_zero (x y : L)
    (hn : IsNilpotent (ad K L x))
    (hcube : ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = 0) :
    nilpotentAdjointExponential x hn y =
      y + ⁅x, y⁆ + (2 : K)⁻¹ • ⁅x, ⁅x, y⁆⁆ := by
  let : Module ℚ L := Module.compHom L (algebraMap ℚ K)
  let : Module ℚ (Module.End K L) :=
    Module.compHom (Module.End K L) (algebraMap ℚ K)
  have hp : ((ad K L x) ^ 3) y = 0 := by
    simpa [pow_apply_eq_iterate] using hcube
  unfold nilpotentAdjointExponential
  simp only [LieDerivation.exp_map_apply]
  have heq : ((LieDerivation.ad K L x).toLinearMap) = ad K L x := by
    ext z
    simp
  rw [heq]
  have hps : ((ad K L x) ^ 3) • y = 0 := by
    simpa only [Module.End.smul_def] using hp
  have hexp := IsNilpotent.exp_smul_eq_sum hps hn
  simp only [Module.End.smul_def] at hexp
  have hhalf (z : L) : ((2 : ℚ)⁻¹) • z = (2 : K)⁻¹ • z := by
    change (algebraMap ℚ K ((2 : ℚ)⁻¹)) • z = _
    norm_num
  simpa [Finset.sum_range_succ, Module.End.smul_def, pow_apply_eq_iterate,
    hhalf] using hexp

/-- The three nilpotent adjoint exponentials give the rank-one reflection
on a vector whose `e` and `f` brackets have opposite weights. -/
theorem sl2_adjoint_reflection (h e f t : L) (a : K)
    (hs : IsSl2Triple h e f)
    (he : IsNilpotent (ad K L e)) (hf : IsNilpotent (ad K L (-f)))
    (hte : ⁅t, e⁆ = a • e) (htf : ⁅t, f⁆ = (-a) • f) :
    nilpotentAdjointExponential e he
        (nilpotentAdjointExponential (-f) hf (nilpotentAdjointExponential e he t)) =
      t - a • h := by
  have het : ⁅e, t⁆ = (-a) • e := by
    calc
      ⁅e, t⁆ = -⁅t, e⁆ := (lie_skew e t).symm
      _ = (-a) • e := by rw [hte, neg_smul]
  have hft : ⁅f, t⁆ = a • f := by
    calc
      ⁅f, t⁆ = -⁅t, f⁆ := (lie_skew f t).symm
      _ = a • f := by rw [htf, neg_smul, neg_neg]
  have heh : ⁅e, h⁆ = (-(2 : K)) • e := by
    calc
      ⁅e, h⁆ = -⁅h, e⁆ := (lie_skew e h).symm
      _ = (-(2 : K)) • e := by rw [hs.lie_h_e_smul K, neg_smul]
  have hfh : ⁅f, h⁆ = (2 : K) • f := by
    calc
      ⁅f, h⁆ = -⁅h, f⁆ := (lie_skew f h).symm
      _ = (2 : K) • f := by rw [hs.lie_lie_smul_f K, neg_neg]
  have hfe : ⁅f, e⁆ = -h := by
    calc
      ⁅f, e⁆ = -⁅e, f⁆ := (lie_skew f e).symm
      _ = -h := by rw [hs.lie_e_f]
  have hee : ⁅e, e⁆ = 0 := lie_self e
  have hff : ⁅f, f⁆ = 0 := lie_self f
  have he1 : nilpotentAdjointExponential e he t = t - a • e := by
    rw [exp_ad_apply_of_sq_zero e t he]
    · rw [het]; simp [sub_eq_add_neg]
    · rw [het, lie_smul, hee, smul_zero]
  have hmid1 : ⁅-f, t - a • e⁆ = (-a) • f - a • h := by
    simp [lie_sub, lie_smul, hft, hfe, neg_smul]
  have hmid2 : ⁅-f, ⁅-f, t - a • e⁆⁆ = (2 * a) • f := by
    rw [hmid1]
    simp [lie_sub, lie_smul, hfh, smul_smul]
    module
  have hmid3 : ⁅-f, ⁅-f, ⁅-f, t - a • e⁆⁆⁆ = 0 := by
    rw [hmid2]
    simp [lie_smul]
  have hmid : nilpotentAdjointExponential (-f) hf (t - a • e) = t - a • e - a • h := by
    rw [exp_ad_apply_of_cube_zero (-f) (t - a • e) hf hmid3, hmid2, hmid1]
    module
  have hlast1 : ⁅e, t - a • e - a • h⁆ = a • e := by
    simp [lie_sub, lie_smul, het, heh, smul_smul]
    module
  have hlast2 : ⁅e, ⁅e, t - a • e - a • h⁆⁆ = 0 := by
    rw [hlast1, lie_smul, hee, smul_zero]
  rw [he1, hmid, exp_ad_apply_of_sq_zero e (t - a • e - a • h) he hlast2,
    hlast1]
  module

end ReductiveGroups
