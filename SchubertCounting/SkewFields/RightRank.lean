module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Data.Matrix.Mul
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
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-! # Ranks of matrices over a division ring

Over a division ring `E` a matrix `A` acts on columns from the left, and the scalars act on columns
from the right. So `f ↦ A f` is linear for the right action, i.e. for `Eᵐᵒᵖ`
(`SkewFields.mulVecRight`). Its kernel is the right kernel of `A`; `SkewFields.rightNullity A`
is its dimension and `SkewFields.rightRank A` the dimension of the span of the columns, with
`rightRank A + rightNullity A = n` (`SkewFields.rightRank_add_rightNullity`).

Ranks do not change when the entries are viewed in a larger division ring
(`SkewFields.rightNullity_map_subtype`): right-independent columns over a division subring `S`
stay independent over `E`, by expanding the coefficients in a basis of `E` as a left `S`-vector
space (`SkewFields.linearIndependent_map_of_smul_eq`). In particular,
elimination over `𝔻` gives the same rank over `𝒩`.
-/

@[expose] public section

namespace SkewFields

open Module MulOpposite

section Rank

variable {E : Type*} [DivisionRing E]

/-- A division ring is a one-dimensional right vector space over itself. -/
def opEquivSelf : E ≃ₗ[Eᵐᵒᵖ] Eᵐᵒᵖ where
  toFun := op
  invFun := unop
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- A division ring is finite dimensional over its opposite ring. -/
instance : Module.Finite Eᵐᵒᵖ E := Module.Finite.equiv (opEquivSelf (E := E)).symm

/-- A division ring has dimension one over its opposite ring. -/
theorem finrank_op_self : finrank Eᵐᵒᵖ E = 1 := by
  rw [(opEquivSelf (E := E)).finrank_eq, Module.finrank_self]

variable {m n : Type*} [Fintype n]

/-- Left multiplication of columns by a matrix, linear for the right scalar action. -/
def mulVecRight (A : Matrix m n E) : (n → E) →ₗ[Eᵐᵒᵖ] (m → E) where
  toFun f := A.mulVec f
  map_add' f g := Matrix.mulVec_add A f g
  map_smul' c f := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul_unop, RingHom.id_apply,
      Finset.sum_mul, mul_assoc]

/-- `mulVecRight A` is multiplication of columns by `A`. -/
theorem mulVecRight_apply (A : Matrix m n E) (f : n → E) : mulVecRight A f = A.mulVec f := rfl

/-- The right kernel of a matrix. -/
def rightKer (A : Matrix m n E) : Submodule Eᵐᵒᵖ (n → E) := LinearMap.ker (mulVecRight A)

/-- A column lies in the right kernel exactly when `A f = 0`. -/
theorem mem_rightKer {A : Matrix m n E} {f : n → E} : f ∈ rightKer A ↔ A.mulVec f = 0 :=
  Iff.rfl

/-- The dimension of the right kernel. -/
noncomputable def rightNullity (A : Matrix m n E) : ℕ := finrank Eᵐᵒᵖ (rightKer A)

/-- The rank: the dimension of the right span of the columns. -/
noncomputable def rightRank (A : Matrix m n E) : ℕ :=
  finrank Eᵐᵒᵖ (LinearMap.range (mulVecRight A))

/-- The columns `n → E` have dimension `|n|` over `Eᵐᵒᵖ`. -/
theorem finrank_columns : finrank Eᵐᵒᵖ (n → E) = Fintype.card n := by
  rw [Module.finrank_pi_fintype]
  simp [finrank_op_self]

/-- Rank and nullity add up to the number of columns. -/
theorem rightRank_add_rightNullity (A : Matrix m n E) :
    rightRank A + rightNullity A = Fintype.card n := by
  rw [rightRank, rightNullity, rightKer, LinearMap.finrank_range_add_finrank_ker, finrank_columns]

end Rank

section Transfer

variable {K E : Type*} [DivisionRing K] [DivisionRing E] [Module K E] (φ : K →+* E)
  (hφ : ∀ (s : K) (e : E), s • e = φ s * e)
include hφ

/-- Right-independent columns over `K` stay right independent over `E`, when `E` is a left
`K`-vector space through `φ`. -/
theorem linearIndependent_map_of_smul_eq {m ι : Type*} [Fintype ι] {v : ι → m → K}
    (hv : LinearIndependent Kᵐᵒᵖ v) :
    LinearIndependent Eᵐᵒᵖ (fun j x => φ (v j x) : ι → m → E) := by
  classical
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg j
  set b := Module.Basis.ofVectorSpace K E
  have hrow : ∀ x, ∑ i, φ (v i x) * unop (g i) = 0 := fun x => by
    have := congrFun hg x
    simpa [smul_eq_mul_unop] using this
  have hcoef : ∀ β, ∑ i, op (b.repr (unop (g i)) β) • v i = 0 := by
    intro β
    ext x
    have h0 := congrArg (fun e => b.repr e β) (hrow x)
    simp only [map_sum, sum_apply, map_zero, FunLike.coe_zero,
      Pi.zero_apply] at h0
    rw [Finset.sum_apply, Pi.zero_apply, ← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul_unop, unop_op, ← hφ, map_smul, smul_apply,
      smul_eq_mul]
  have hzero : ∀ β, b.repr (unop (g j)) β = 0 := fun β => by
    have := hv _ (hcoef β) j
    simpa using this
  have : unop (g j) = 0 := by
    rw [← b.repr.injective.eq_iff, map_zero]
    ext β
    exact hzero β
  simpa using congrArg op this

end Transfer

section Subfield

variable {E : Type*} [DivisionRing E] (S : Subfield E) {m n : Type*} [Fintype n]

/-- Ranks of matrices over a division subring do not change in the larger division ring. -/
theorem rightNullity_map_subtype (A : Matrix m n S) :
    rightNullity (A.map ((↑) : S → E)) = rightNullity A := by
  set A' := A.map ((↑) : S → E) with hA'
  have hφ : ∀ (s : S) (e : E), s • e = (S.subtype s) * e := fun _ _ => rfl
  have hmap : ∀ f : n → S, A'.mulVec (fun x => (f x : E)) = fun x => ((A.mulVec f) x : E) := by
    intro f; ext x
    simp [A', Matrix.mulVec, dotProduct]
  -- the nullity can only grow
  have h1 : rightNullity A ≤ rightNullity A' := by
    let bK := Module.finBasis Sᵐᵒᵖ (rightKer A)
    have hli := linearIndependent_map_of_smul_eq S.subtype hφ
      (bK.linearIndependent.map' (rightKer A).subtype (Submodule.ker_subtype _))
    have hmem : ∀ j, (fun x => S.subtype (((rightKer A).subtype (bK j)) x)) ∈ rightKer A' := by
      intro j
      have h := (bK j).2
      rw [mem_rightKer] at h ⊢
      change A'.mulVec (fun x => ((bK j : n → S) x : E)) = 0
      rw [hmap, h]
      rfl
    let w : Fin (finrank Sᵐᵒᵖ (rightKer A)) → rightKer A' := fun j => ⟨_, hmem j⟩
    have hw : LinearIndependent Eᵐᵒᵖ w := LinearIndependent.of_comp (rightKer A').subtype hli
    have := hw.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    exact this
  -- the rank can only grow
  have h2 : rightRank A ≤ rightRank A' := by
    let bR := Module.finBasis Sᵐᵒᵖ (LinearMap.range (mulVecRight A))
    have hli := linearIndependent_map_of_smul_eq S.subtype hφ
      (bR.linearIndependent.map' (LinearMap.range (mulVecRight A)).subtype
        (Submodule.ker_subtype _))
    have hmem : ∀ j, (fun x => S.subtype (((LinearMap.range (mulVecRight A)).subtype (bR j)) x))
        ∈ LinearMap.range (mulVecRight A') := by
      intro j
      obtain ⟨f, hf⟩ := (bR j).2
      refine ⟨fun x => (f x : E), ?_⟩
      rw [mulVecRight_apply, hmap, ← mulVecRight_apply, hf]
      rfl
    let w : Fin (finrank Sᵐᵒᵖ (LinearMap.range (mulVecRight A))) →
        LinearMap.range (mulVecRight A') := fun j => ⟨_, hmem j⟩
    have hw : LinearIndependent Eᵐᵒᵖ w :=
      LinearIndependent.of_comp (LinearMap.range (mulVecRight A')).subtype hli
    have := hw.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    exact this
  have e1 := rightRank_add_rightNullity A
  have e2 := rightRank_add_rightNullity A'
  omega

end Subfield

end SkewFields
