module

public import Mathlib.Algebra.Lie.Weights.RootSystem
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
public import Mathlib.Algebra.Lie.Derivation.Killing
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Algebra.Order.Group.Pointwise.Interval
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
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Dynamics.Newton
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.FiniteSpan
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.JordanChevalley
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.BaseChange
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.PID
public import Mathlib.LinearAlgebra.Span.TensorProduct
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
public import Mathlib.RingTheory.Finiteness.Nilpotent
public import Mathlib.RingTheory.Flat.Localization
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
# Root String Nonvanishing

Bridges from roots in a split semisimple Lie algebra to
the sl₂ root-string calculation used for bracket nonvanishing. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

open LieAlgebra LieAlgebra.IsKilling LieModule

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L]

/-- If the next root of an `α`-string exists, its upper-string
coefficient is positive. -/
theorem rootString_chainTopCoeff_pos_of_sum_root
    (α β δ : Weight K H L) (hα : α.IsNonZero)
    (hδ : (δ : H → K) = α + β) :
    0 < chainTopCoeff α β := by
  have hne : rootSpace H ((1 : ℤ) • α + β) ≠ ⊥ := by
    simpa only [one_zsmul, hδ] using δ.genWeightSpace_ne_bot
  have hbound := (rootSpace_zsmul_add_ne_bot_iff α β hα 1).mp hne
  omega

/-- In a finite-dimensional splitting Lie algebra with nondegenerate
Killing form, the bracket of nonzero root vectors is nonzero whenever
their sum is itself a nonzero root. Both input weights are
nonzero roots; the zero-weight case does not satisfy this assertion. -/
theorem rootSpace_lie_ne_zero_of_sum_root
    (α β δ : Weight K H L)
    (hα : α.IsNonZero) (hβ : β.IsNonZero) (_hδnz : δ.IsNonZero)
    (hδ : (δ : H → K) = α + β)
    (x y : L) (hx : x ∈ rootSpace H α) (hy : y ∈ rootSpace H β)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) : ⁅x, y⁆ ≠ 0 := by
  let t := chainTopCoeff α β
  let N := chainLength α β
  have htpos : 0 < t := rootString_chainTopCoeff_pos_of_sum_root α β δ hα hδ
  have htN : t ≤ N := chainTopCoeff_le_chainLength α β
  obtain ⟨h, e, f, hsl2, he, hf⟩ :=
    exists_isSl2Triple_of_weight_isNonZero hα
  obtain rfl := hsl2.h_eq_coroot hα he hf
  obtain ⟨z, hz, hz0⟩ := (chainTop α β).exists_ne_zero
  have hprim : hsl2.HasPrimitiveVectorWith z (N : K) :=
    have hmem := lie_mem_genWeightSpace_of_mem_genWeightSpace he hz
    ⟨hz0, (chainLength_smul α β hz).symm,
      by rwa [genWeightSpace_add_chainTop α β hα] at hmem⟩
  let zβ : L := ((toEnd K L L f) ^ t) z
  have hzβ0 : zβ ≠ 0 :=
    hprim.pow_toEnd_f_ne_zero_of_eq_nat rfl htN
  have hweight : t • (-(α : H → K)) +
      (chainTop α β : H → K) = (β : H → K) := by
    dsimp [t]
    rw [coe_chainTop']
    simp only [smul_neg]
    module
  have hzβ : zβ ∈ rootSpace H β := by
    have hmem := toEnd_pow_apply_mem hf hz t
    change zβ ∈ genWeightSpace L (β : H → K)
    simpa only [zβ, hweight] using hmem
  let n := t - 1
  have hnt : n + 1 = t := by dsimp [n]; omega
  have hnN : n ≤ N := by omega
  have hprev0 : ((toEnd K L L f) ^ n) z ≠ 0 :=
    hprim.pow_toEnd_f_ne_zero_of_eq_nat rfl hnN
  have htnz : (t : K) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt htpos
  have hNn : ((N : K) - (n : K)) ≠ 0 := by
    intro heq
    have hcast : (N : K) = (n : K) := sub_eq_zero.mp heq
    have hnat : N = n := Nat.cast_injective hcast
    omega
  have hfactor : (t : K) * ((N : K) - (n : K)) ≠ 0 :=
    mul_ne_zero htnz hNn
  have hformula : ⁅e, zβ⁆ =
      ((t : K) * ((N : K) - (n : K))) • ((toEnd K L L f ^ n) z) := by
    simpa only [zβ, ← hnt, Nat.cast_add, Nat.cast_one] using
      hprim.lie_e_pow_succ_toEnd_f n
  have hez : ⁅e, zβ⁆ ≠ 0 := by
    rw [hformula]
    exact smul_ne_zero hfactor hprev0
  obtain ⟨cy, hcy⟩ :=
    (finrank_eq_one_iff_of_ne_zero' (⟨zβ, hzβ⟩ : rootSpace H β)
      (by simpa using hzβ0)).mp (finrank_rootSpace_eq_one β hβ) ⟨y, hy⟩
  have hyrepr : y = cy • zβ := by simpa using hcy.symm
  have hcy0 : cy ≠ 0 := by
    intro hc
    apply hy0
    simpa [hc] using hyrepr
  obtain ⟨cx, hcx⟩ :=
    (finrank_eq_one_iff_of_ne_zero' (⟨e, he⟩ : rootSpace H α)
      (by simpa using hsl2.e_ne_zero)).mp
      (finrank_rootSpace_eq_one α hα) ⟨x, hx⟩
  have hxrepr : x = cx • e := by simpa using hcx.symm
  have hcx0 : cx ≠ 0 := by
    intro hc
    apply hx0
    simpa [hc] using hxrepr
  rw [hxrepr, hyrepr, smul_lie, lie_smul, smul_smul]
  exact smul_ne_zero (mul_ne_zero hcx0 hcy0) hez

end ReductiveGroups
