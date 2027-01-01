module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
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
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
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
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Polynomial.Ideal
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

/-! # Integral points with prescribed reduction -/

@[expose] public section

namespace Counting

open IsLocalRing TensorProduct

variable (R : Type*) [CommRing R] [IsLocalRing R]
variable {B : Type*} [CommRing B] [Algebra R B]

/-- Integral points whose reduction has a given kernel. -/
def ResiduePoints (p : Ideal B) :=
  {f : B →ₐ[R] R // RingHom.ker ((residue R).comp f.toRingHom) = p}

/-- Integral points on a local ring correspond to integral points of the algebra
whose reduction is the prime being localized at. -/
noncomputable def localizationPointsEquiv (p : Ideal B) [p.IsPrime] :
    (Localization.AtPrime p →ₐ[R] R) ≃ ResiduePoints R p := by
  let L := Localization.AtPrime p
  let j : B →ₐ[R] L := IsScalarTower.toAlgHom R B L
  let _ : IsLocalRing L := IsLocalization.AtPrime.isLocalRing L p
  let restrict : (L →ₐ[R] R) → ResiduePoints R p := fun f => by
    let g := (residue R).comp f.toRingHom
    have hg : Function.Surjective g := by
      intro y
      obtain ⟨r, rfl⟩ := residue_surjective y
      refine ⟨algebraMap R L r, ?_⟩
      simp [g]
    have hM : RingHom.ker g = maximalIdeal L :=
      IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective g hg)
    refine ⟨f.comp j, ?_⟩
    change RingHom.ker (g.comp (algebraMap B L)) = p
    rw [← RingHom.comap_ker, hM]
    exact IsLocalization.AtPrime.under_maximalIdeal L p
  let hunit (f : ResiduePoints R p) (a : p.primeCompl) : IsUnit (f.val a) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    intro h
    have h' : (a : B) ∈ RingHom.ker ((residue R).comp f.val.toRingHom) := h
    rw [f.property] at h'
    exact a.property h'
  let lift (f : ResiduePoints R p) : L →ₐ[R] R := IsLocalization.liftAlgHom (hunit f)
  refine ⟨restrict, lift, ?_, ?_⟩
  · intro f
    apply IsLocalization.algHom_ext p.primeCompl
    ext x
    change IsLocalization.lift (hunit (restrict f)) (algebraMap B L x) = f (algebraMap B L x)
    rw [IsLocalization.lift_eq]
    rfl
  · intro f
    apply Subtype.ext
    ext x
    change IsLocalization.lift (hunit f) (algebraMap B L x) = f.val x
    rw [IsLocalization.lift_eq]
    rfl

/-- Fixing the reduction kernel of an integral point is equivalent to fixing its
evaluation map over the residue field. -/
def residueKernelPointsEquiv (t : B →ₐ[R] ResidueField R) :
    ResiduePoints R (RingHom.ker t.toRingHom) ≃
      {f : B →ₐ[R] R // (residue R).comp f.toRingHom = t.toRingHom} where
  toFun f := ⟨f.val, by
    ext b
    obtain ⟨r, hr⟩ := residue_surjective (t b)
    have hd : b - algebraMap R B r ∈ RingHom.ker t.toRingHom := by
      change t (b - algebraMap R B r) = 0
      rw [map_sub, t.commutes]
      exact sub_eq_zero.mpr hr.symm
    rw [← f.property] at hd
    change residue R (f.val (b - algebraMap R B r)) = 0 at hd
    rw [map_sub, f.val.commutes, Algebra.algebraMap_self, RingHom.id_apply, map_sub] at hd
    exact (sub_eq_zero.mp hd).trans hr⟩
  invFun f := ⟨f.val, congrArg (fun g : B →+* ResidueField R => RingHom.ker g) f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)
local notation "O" => v.valuationSubring

/-- Points of an integral valuation-ring algebra over the fraction field are integral. -/
noncomputable def valuationIntegralPointEquiv {C : Type*} [CommRing C] [Algebra O C]
    [Algebra.IsIntegral O C] : (C →ₐ[O] K) ≃ (C →ₐ[O] O) := by
  let lift (f : C →ₐ[O] K) : C →ₐ[O] O :=
    { toRingHom := f.toRingHom.codRestrict v.valuationSubring.toSubring fun x => by
        obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
          ((Algebra.IsIntegral.isIntegral (R := O) x).map f)
        change f x ∈ v.valuationSubring.toSubring
        rw [← ha]
        exact a.property
      commutes' := fun a => Subtype.ext (f.commutes a) }
  refine ⟨lift, fun f => (Algebra.ofId O K).comp f, ?_, ?_⟩
  · intro f
    ext x
    rfl
  · intro f
    ext x
    rfl

/-- The generic points of a finite local algebra over a valuation ring
can be read as integral points having the specified residue. -/
noncomputable def genericLocalPointsEquiv {C : Type*} [CommRing C] [Algebra O C]
    (p : Ideal C) [p.IsPrime] [Module.Finite O (Localization.AtPrime p)] :
    (K ⊗[O] Localization.AtPrime p →ₐ[K] K) ≃ ResiduePoints O p :=
  (AlgHom.liftEquiv O K (Localization.AtPrime p) K).symm.trans <|
    (valuationIntegralPointEquiv v).trans (localizationPointsEquiv O p)

end Counting
