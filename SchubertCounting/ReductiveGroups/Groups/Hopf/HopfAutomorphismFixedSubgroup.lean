module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.HopfAlgebra.Basic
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.SnakeLemma
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.SModEq.Pow
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Ideal.IsPrincipal
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.WithTopology
public import TauCeti.Algebra.HopfAlgebra.TensorShear
public import TauCeti.Algebra.Module.LinearMap.EndQuotient
public import TauCeti.Algebra.Module.LocalizedModule.Basic
public import TauCeti.Algebra.Module.Projective.LinearMap
public import TauCeti.Algebra.Module.Submodule.Map
public import TauCeti.Data.Fin.SuccAbove
public import TauCeti.Data.Fin.Tuple.Basic
public import TauCeti.GroupTheory.Index.Exact
public import TauCeti.LinearAlgebra.Dual.Divisibility
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.LinearAlgebra.Isomorphisms
public import TauCeti.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.Submodule.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Tower
public import TauCeti.RingTheory.Flat.FractionRing
public import TauCeti.RingTheory.Flat.NonZeroDivisors
public import TauCeti.RingTheory.Flat.TensorProduct
public import TauCeti.RingTheory.Flat.TorsionFree
public import TauCeti.RingTheory.Ideal.Colon
public import TauCeti.RingTheory.Ideal.Extended
public import TauCeti.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Ideal.Span.Pair
public import TauCeti.RingTheory.Regular.IsSMulRegular
public import TauCeti.RingTheory.Regular.Pair
public import TauCeti.RingTheory.RingHom.Quotient
public import TauCeti.RingTheory.TensorProduct.IsIntegral
public import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Hopf Automorphism Fixed Subgroup

The exact fixed subgroup for an arbitrary family of coordinate Hopf
automorphisms. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

open TauCeti WithConv
open scoped TensorProduct

variable {K B : Type*} [Field K] [CommRing B] [HopfAlgebra K B]
variable {ι : Type*}

/-- Differences cutting out common fixed points. -/
def hopfAutomorphismDifferenceSet (e : ι → B ≃ₐc[K] B) : Set B :=
  {x | ∃ i b, x = e i b - b}

/-- The ordinary ideal generated by the differences, before adding any
Hopf closure. -/
def hopfAutomorphismDifferenceIdeal (e : ι → B ≃ₐc[K] B) : Ideal B :=
  Ideal.span (hopfAutomorphismDifferenceSet e)

private theorem tensorMap_sub_mem
    (f : B →ₐ[K] B) (I : Ideal B)
    (hI : ∀ b, f b - b ∈ I) (z : B ⊗[K] B) :
    Algebra.TensorProduct.map f f z - z ∈
      Ideal.leftTensorIdeal (R := K) (A := B) (B := B) I ⊔
        Ideal.rightTensorIdeal (R := K) (A := B) (B := B) I := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul]
      have hcalc : f a ⊗ₜ[K] f b - a ⊗ₜ[K] b =
          (f a - a) ⊗ₜ[K] f b + a ⊗ₜ[K] (f b - b) := by
        rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        abel
      rw [hcalc]
      exact add_mem
        (Ideal.mem_sup_left (Ideal.tmul_mem_leftTensorIdeal
          (R := K) (A := B) (B := B) (hI a) (f b)))
        (Ideal.mem_sup_right (Ideal.tmul_mem_rightTensorIdeal
          (R := K) (A := B) (B := B) a (hI b)))
  | add x y hx hy =>
      simpa only [map_add, add_sub_add_comm] using add_mem hx hy

/-- The ordinary difference ideal is already a Hopf ideal. Its underlying
ideal is definitionally the ordinary span of the differences. -/
def hopfAutomorphismFixedHopfIdeal (e : ι → B ≃ₐc[K] B) : HopfIdeal K B :=
  HopfIdeal.ofSpan (hopfAutomorphismDifferenceSet e)
    (by
      intro x hx
      obtain ⟨i, b, rfl⟩ := hx
      let f := (e i).toBialgHom
      have hcomm := BialgHomClass.map_comp_comulAlgHom f
      have hΔ : Coalgebra.comul (R := K) (e i b - b) =
          Algebra.TensorProduct.map f.toAlgHom f.toAlgHom
            (Coalgebra.comul (R := K) b) - Coalgebra.comul (R := K) b := by
        rw [map_sub]
        have hm : Coalgebra.comul (R := K) (f b) =
            Algebra.TensorProduct.map f.toAlgHom f.toAlgHom
              (Coalgebra.comul (R := K) b) := by
          exact (congrArg (fun h : B →ₐ[K] B ⊗[K] B => h b) hcomm).symm
        exact congrArg (fun z : B ⊗[K] B => z - Coalgebra.comul (R := K) b) hm
      rw [hΔ]
      apply tensorMap_sub_mem f.toAlgHom (hopfAutomorphismDifferenceIdeal e)
      intro c
      exact Ideal.subset_span ⟨i, c, rfl⟩)
    (by
      intro x hx
      obtain ⟨i, b, rfl⟩ := hx
      change Bialgebra.counitAlgHom K B (e i b - b) = 0
      rw [map_sub]
      have hε := BialgHomClass.counitAlgHom_comp (e i).toBialgHom
      have heq := congrArg (fun h : B →ₐ[K] K => h b) hε
      simp)
    (by
      intro x hx
      obtain ⟨i, b, rfl⟩ := hx
      let f := (e i).toBialgHom
      change HopfAlgebra.antipode K (f b - b) ∈ Ideal.span (hopfAutomorphismDifferenceSet e)
      rw [map_sub, ← BialgHomClass.map_antipode f]
      exact Ideal.subset_span ⟨i, HopfAlgebra.antipode K b, rfl⟩)

/-- The equality is

```lean
(hopfAutomorphismFixedHopfIdeal e).toIdeal =
      hopfAutomorphismDifferenceIdeal e
```
-/
@[simp] theorem hopfAutomorphismFixedHopfIdeal_toIdeal
    (e : ι → B ≃ₐc[K] B) :
    (hopfAutomorphismFixedHopfIdeal e).toIdeal =
      hopfAutomorphismDifferenceIdeal e :=
  HopfIdeal.ofSpan_toIdeal _ _ _ _

/-- For every commutative value algebra, the quotient's points are exactly
those fixed by every coordinate Hopf automorphism in the family. -/
theorem mem_hopfAutomorphismFixed_iff
    (e : ι → B ≃ₐc[K] B)
    {A : Type*} [CommRing A] [Algebra K A]
    (g : WithConv (B →ₐ[K] A)) :
    g ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (CommHopfAlgCat.of K B) (hopfAutomorphismFixedHopfIdeal e)
      (CommAlgCat.of K A) ↔
      ∀ i, g.ofConv.comp (e i).toAlgEquiv.toAlgHom = g.ofConv := by
  rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  constructor
  · intro hg i
    apply AlgHom.ext
    intro b
    have hmem : e i b - b ∈ hopfAutomorphismFixedHopfIdeal e := by
      rw [← HopfIdeal.mem_toIdeal, hopfAutomorphismFixedHopfIdeal_toIdeal]
      exact Ideal.subset_span ⟨i, b, rfl⟩
    have hz := hg (e i b - b) hmem
    change g.ofConv (e i b - b) = 0 at hz
    change g.ofConv (e i b) = g.ofConv b
    simpa only [map_sub, sub_eq_zero] using hz
  · intro hfix b hb
    have hker : (hopfAutomorphismFixedHopfIdeal e).toIdeal ≤
        RingHom.ker g.ofConv.toRingHom := by
      rw [hopfAutomorphismFixedHopfIdeal_toIdeal,
        hopfAutomorphismDifferenceIdeal]
      apply Ideal.span_le.mpr
      intro x hx
      obtain ⟨i, c, rfl⟩ := hx
      change g.ofConv (e i c - c) = 0
      rw [map_sub, sub_eq_zero]
      have hc := congrArg (fun f : B →ₐ[K] A => f c) (hfix i)
      exact hc
    exact RingHom.mem_ker.mp (hker ((HopfIdeal.mem_toIdeal).mpr hb))

end ReductiveGroups
