module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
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
public import Lean.Meta.Tactic.Simp.Attr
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
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-! # Laurent binomial quotients and quotient group algebras -/

@[expose] public section

namespace Counting

open MonoidAlgebra

section Quotient

variable {k G ι : Type*} [CommRing k] [CommGroup G]

/-- The ideal of monomial equations with prescribed unit values in a group algebra. -/
noncomputable def monomialBinomialIdeal (g : ι → G) (b : ι → kˣ) : Ideal (MonoidAlgebra k G) :=
  Ideal.span (Set.range fun i =>
    MonoidAlgebra.of k G (g i) - algebraMap k (MonoidAlgebra k G) (b i : k))

/-- Translating by a character identifies the Laurent binomial algebra with the group algebra
of the exponent group modulo the subgroup of the equations. -/
noncomputable def binomialQuotientEquiv (g : ι → G) (χ : G →* kˣ) :
    (MonoidAlgebra k G ⧸ monomialBinomialIdeal g (χ ∘ g)) ≃ₐ[k]
      MonoidAlgebra k (G ⧸ Subgroup.closure (Set.range g)) := by
  let H := Subgroup.closure (Set.range g)
  let I := monomialBinomialIdeal g (χ ∘ g)
  let B := MonoidAlgebra k G ⧸ I
  letI : CommRing B := Ideal.Quotient.commRing I
  let C := MonoidAlgebra k (G ⧸ H)
  let p := Ideal.Quotient.mkₐ k I
  let q := QuotientGroup.mk' H
  let φ : G →* C :=
    ((algebraMap k C).toMonoidHom.comp ((Units.coeHom k).comp χ)) *
      ((MonoidAlgebra.of k _).comp q)
  let F := MonoidAlgebra.lift k C G φ
  have hF (x : G) :
      F (MonoidAlgebra.of k G x) = algebraMap k C (χ x : k) * MonoidAlgebra.of k _ (q x) := by
    dsimp only [F]
    rw [MonoidAlgebra.lift_of]
    rfl
  have hI : I ≤ RingHom.ker (F : MonoidAlgebra k G →+* C) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hq : q (g i) = 1 := (QuotientGroup.eq_one_iff (g i)).mpr
      (Subgroup.subset_closure (Set.mem_range_self i))
    change F (MonoidAlgebra.of k G (g i) - algebraMap k _ (χ (g i) : k)) = 0
    rw [map_sub, hF, hq, map_one, mul_one, F.commutes, sub_self]
  let Fq := Ideal.Quotient.liftₐ I F fun _ hx => hI hx
  have hFq (x : G) :
      Fq (p (MonoidAlgebra.of k G x)) =
        algebraMap k C (χ x : k) * MonoidAlgebra.of k _ (q x) := hF x
  let α : G →* Bˣ := ((p : MonoidAlgebra k G →* B).comp (MonoidAlgebra.of k G)).toHomUnits
  let β : G →* Bˣ := (Units.map (algebraMap k B).toMonoidHom).comp χ
  let η : G →* Bˣ :=
    { toFun := fun x => α x * (β x)⁻¹
      map_one' := by simp
      map_mul' x y := by
        simp only [map_mul, mul_inv_rev]
        ac_rfl }
  have hη : H ≤ MonoidHom.ker η := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    have h : p (MonoidAlgebra.of k G (g i)) = algebraMap k B (χ (g i) : k) := by
      rw [← p.commutes, ← sub_eq_zero, ← map_sub]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr <| Ideal.subset_span ⟨i, rfl⟩
    have hEq : α (g i) = β (g i) := Units.ext h
    change α (g i) * (β (g i))⁻¹ = 1
    rw [hEq, mul_inv_cancel]
  let ψ : (G ⧸ H) →* B := (Units.coeHom B).comp (QuotientGroup.lift H η hη)
  let J := MonoidAlgebra.lift k B (G ⧸ H) ψ
  have hJ (x : G) :
      J (MonoidAlgebra.of k _ (q x)) =
        p (MonoidAlgebra.of k G x) * algebraMap k B ((χ x)⁻¹ : kˣ) := by
    dsimp only [J]
    rw [MonoidAlgebra.lift_of]
    change (↑(QuotientGroup.lift H η hη (x : G ⧸ H)) : B) = _
    rw [QuotientGroup.lift_mk]
    change (↑(α x * (β x)⁻¹) : B) = _
    rw [Units.val_mul]
    have hβ : ((β x)⁻¹ : Bˣ).val = algebraMap k B ((χ x)⁻¹ : kˣ) := by
      change (((Units.map (algebraMap k B).toMonoidHom (χ x))⁻¹ : Bˣ) : B) = _
      rw [← map_inv]
      rfl
    rw [hβ]
    rfl
  have hCancel (b : kˣ) : (b : k) * (b⁻¹ : kˣ) = 1 := by
    simp
  have hJF : J.comp F = p := by
    apply (MonoidAlgebra.lift k B G).symm.injective
    apply MonoidHom.ext
    intro x
    change J (F (MonoidAlgebra.of k G x)) = p (MonoidAlgebra.of k G x)
    rw [hF, map_mul, J.commutes, hJ, mul_left_comm,
      ← (algebraMap k B).map_mul, hCancel, map_one, mul_one]
  have hFJ : Fq.comp J = AlgHom.id k C := by
    apply (MonoidAlgebra.lift k C (G ⧸ H)).symm.injective
    apply MonoidHom.ext
    intro t
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H t
    change Fq (J (MonoidAlgebra.of k _ (q x))) = MonoidAlgebra.of k _ (q x)
    rw [hJ, map_mul, Fq.commutes, hFq, mul_right_comm,
      ← (algebraMap k C).map_mul, hCancel, map_one, one_mul]
  apply AlgEquiv.ofAlgHom Fq J hFJ
  apply AlgHom.ext
  intro b
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact DFunLike.congr_fun hJF x

end Quotient

end Counting
