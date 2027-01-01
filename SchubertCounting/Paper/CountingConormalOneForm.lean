module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic.LinearCombination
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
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
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-! # The canonical one-form in cotangent coordinates -/

@[expose] public section

namespace Counting

open scoped Matrix

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {ι : Type*} [Fintype ι]

local notation "Cot" => (ι → L) × (ι → L)

private def formPair : LinearMap.BilinForm L Cot :=
  LinearMap.mk₂ L (fun x y => x.2 ⬝ᵥ y.1 - y.2 ⬝ᵥ x.1)
    (by intro x y z; simp only [Prod.snd_add, Prod.fst_add, add_dotProduct, dotProduct_add]; abel)
    (by
      intro r x y
      change (r • x.2) ⬝ᵥ y.1 - y.2 ⬝ᵥ (r • x.1) = r • (x.2 ⬝ᵥ y.1 - y.2 ⬝ᵥ x.1)
      rw [smul_dotProduct, dotProduct_smul, smul_sub])
    (by intro x y z; simp only [Prod.snd_add, Prod.fst_add, add_dotProduct, dotProduct_add]; abel)
    (by
      intro r x y
      change x.2 ⬝ᵥ (r • y.1) - (r • y.2) ⬝ᵥ x.1 = r • (x.2 ⬝ᵥ y.1 - y.2 ⬝ᵥ x.1)
      rw [smul_dotProduct, dotProduct_smul, smul_sub])

private theorem formPair_apply (v w : Cot) :
    formPair v w = v.2 ⬝ᵥ w.1 - w.2 ⬝ᵥ v.1 := rfl

private theorem formPair_refl : (formPair : LinearMap.BilinForm L Cot).IsRefl := by
  intro v w h
  rw [formPair_apply] at h ⊢
  exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm

private theorem formPair_left (v : Cot) (h : ∀ w, formPair v w = 0) : v = 0 := by
  classical
  have h₁ : v.1 = 0 := funext fun i => by
    change v.1 i = 0
    have hi := h (0, Pi.single i 1)
    simpa only [formPair_apply, dotProduct_zero, single_one_dotProduct, zero_sub, neg_eq_zero]
      using hi
  have h₂ : v.2 = 0 := funext fun i => by
    change v.2 i = 0
    have hi := h (Pi.single i 1, 0)
    simpa only [formPair_apply, zero_dotProduct, dotProduct_single_one, sub_zero] using hi
  exact Prod.ext h₁ h₂

private theorem formPair_nondegenerate :
    (formPair : LinearMap.BilinForm L Cot).Nondegenerate :=
  ⟨formPair_left, fun v h => formPair_left v fun w => formPair_refl w v (h w)⟩

/-- A zero pullback of the canonical one-form makes its exterior differential vanish.

The displayed expression is the cotangent-coordinate differential, computed by the
derivation commutator, which is again a derivation in arbitrary characteristic. -/
theorem cotangent_differential_zero (x ξ : ι → L)
    (h : ∀ D : Derivation K L L, ∑ i, ξ i * D (x i) = 0)
    (D E : Derivation K L L) :
    (fun i => D (ξ i)) ⬝ᵥ (fun i => E (x i)) -
      (fun i => E (ξ i)) ⬝ᵥ (fun i => D (x i)) = 0 := by
  classical
  have hD := congrArg D (h E)
  have hE := congrArg E (h D)
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_zero, Finset.sum_add_distrib]
    at hD hE
  have hDE : (∑ i, ξ i * D (E (x i))) - (∑ i, ξ i * E (D (x i))) = 0 := by
    simpa only [Derivation.commutator_apply, mul_sub, Finset.sum_sub_distrib] using h ⁅D, E⁆
  have hcomm (D E : Derivation K L L) :
      (∑ i, E (x i) * D (ξ i)) = ∑ i, D (ξ i) * E (x i) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hcomm D E] at hD
  rw [hcomm E D] at hE
  simp only [dotProduct]
  linear_combination hD - hE - hDE

private def derivationConstants (D : Derivation K L L) : IntermediateField K L where
  carrier := {x | D x = 0}
  zero_mem' := map_zero D
  one_mem' := D.map_one_eq_zero
  add_mem' := by
    intro x y hx hy
    change D x = 0 at hx
    change D y = 0 at hy
    change D (x + y) = 0
    simp [hx, hy]
  mul_mem' := by
    intro x y hx hy
    change D x = 0 at hx
    change D y = 0 at hy
    change D (x * y) = 0
    simp [hx, hy]
  inv_mem' := by
    intro x hx
    change D x = 0 at hx
    change D x⁻¹ = 0
    simp [Derivation.leibniz_inv, hx]
  algebraMap_mem' := D.map_algebraMap

omit [Fintype ι] in
private theorem injective_cotangent_eval (x ξ : ι → L)
    (hgen : IntermediateField.adjoin K (Set.range x ∪ Set.range ξ) = ⊤) :
    Function.Injective (fun D : Derivation K L L => (D ∘ x, D ∘ ξ)) := by
  intro D E he
  have hx := congrArg Prod.fst he
  have hξ := congrArg Prod.snd he
  have hle : IntermediateField.adjoin K (Set.range x ∪ Set.range ξ) ≤
      derivationConstants (D - E) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · change (D - E) (x i) = 0
      rw [sub_apply]
      exact sub_eq_zero.mpr (congrFun hx i)
    · change (D - E) (ξ i) = 0
      rw [sub_apply]
      exact sub_eq_zero.mpr (congrFun hξ i)
  rw [hgen] at hle
  ext z
  have hz : (D - E) z = 0 := hle (show z ∈ (⊤ : IntermediateField K L) from trivial)
  rw [sub_apply] at hz
  exact sub_eq_zero.mp hz

/-- An injective cotangent-coordinate differential identifies the tangent space with
an isotropic subspace of the ambient cotangent space. -/
theorem cotangent_finrank_le_of_injective (x ξ : ι → L)
    (hinj : Function.Injective (fun D : Derivation K L L => (D ∘ x, D ∘ ξ)))
    (h : ∀ D : Derivation K L L, ∑ i, ξ i * D (x i) = 0) :
    Module.finrank L (Derivation K L L) ≤ Fintype.card ι := by
  classical
  let e : Derivation K L L →ₗ[L] Cot :=
    { toFun := fun D => (D ∘ x, D ∘ ξ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Function.Injective e := hinj
  let W := LinearMap.range e
  let B : LinearMap.BilinForm L Cot := formPair
  have hW : W ≤ B.orthogonal W := by
    rintro _ ⟨D, rfl⟩ _ ⟨E, rfl⟩
    exact cotangent_differential_zero x ξ h E D
  have hdim := B.finrank_add_finrank_orthogonal formPair_refl W
  rw [B.orthogonal_top_eq_bot formPair_nondegenerate, inf_bot_eq, finrank_bot, add_zero]
    at hdim
  have hj := Submodule.finrank_mono hW
  have heqdim : Module.finrank L W = Module.finrank L (Derivation K L L) :=
    LinearMap.finrank_range_of_inj he
  simp only [Module.finrank_prod, Module.finrank_pi] at hdim
  omega

/-- The field-valued tangent space of an isotropic cotangent-coordinate locus has at most
half the ambient dimension. The coordinates are taken in its function field. -/
theorem cotangent_finrank_le (x ξ : ι → L)
    (hgen : IntermediateField.adjoin K (Set.range x ∪ Set.range ξ) = ⊤)
    (h : ∀ D : Derivation K L L, ∑ i, ξ i * D (x i) = 0) :
    Module.finrank L (Derivation K L L) ≤ Fintype.card ι :=
  cotangent_finrank_le_of_injective x ξ (injective_cotangent_eval x ξ hgen) h

end Counting
