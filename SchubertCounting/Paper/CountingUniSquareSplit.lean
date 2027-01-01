module

public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice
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
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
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
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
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
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.RingTheory.SimpleRing.Congr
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

/-! # Splitting fields of division algebras finite-dimensional over their center

Let `D` be a division ring with center `Z`, finite-dimensional over `Z`.

* `center_tensor_isSimpleRing`: for every field `Ω` over `Z`, the algebra `Ω ⊗_Z D` is simple.
  A nonzero element of a two-sided ideal with the fewest nonzero coordinates in a `Z`-basis of
  `Ω` may be normalized to have one coordinate `1`; commutators with `D` then vanish, so all its
  coordinates are central and the element is `ω ⊗ 1` with `ω ≠ 0`, a unit.
* `exists_splitting_embedding`: for `Ω` an algebraic closure of `Z`, Wedderburn–Artin gives
  `Ω ⊗_Z D ≅ Mat_r(Ω)`; the composite `ι : D → Ω ⊗_Z D ≅ Mat_r(Ω)` is injective and sends each
  central `z` to the scalar matrix of `z`. This is the splitting field `Ω` with
  `D ⊗_{Cent D} Ω ≅ Mat_r(Ω)` used in the proof of Proposition 7.40.
-/

@[expose] public section

namespace Counting.UniSquare

open TensorProduct Module

universe u v

section Simple

variable {D : Type u} [DivisionRing D] {Ω : Type v} [Field Ω] [Algebra (Subring.center D) Ω]

local notation "Z" => Subring.center D

private theorem rep_mul_left [DecidableEq (Basis.ofVectorSpaceIndex Z Ω)] (d : D)
    (x : Ω ⊗[Z] D) (i : Basis.ofVectorSpaceIndex Z Ω) :
    equivFinsuppOfBasisLeft (Basis.ofVectorSpace Z Ω) ((1 ⊗ₜ d) * x) i =
      d * equivFinsuppOfBasisLeft (Basis.ofVectorSpace Z Ω) x i := by
  induction x using TensorProduct.inductionOn with
  | tmul ω e =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, equivFinsuppOfBasisLeft_apply_tmul_apply,
      equivFinsuppOfBasisLeft_apply_tmul_apply, Algebra.mul_smul_comm]
  | add x y hx hy => rw [mul_add, map_add, map_add, add_apply, add_apply, hx, hy,
      mul_add]

private theorem rep_mul_right [DecidableEq (Basis.ofVectorSpaceIndex Z Ω)] (d : D)
    (x : Ω ⊗[Z] D) (i : Basis.ofVectorSpaceIndex Z Ω) :
    equivFinsuppOfBasisLeft (Basis.ofVectorSpace Z Ω) (x * (1 ⊗ₜ d)) i =
      equivFinsuppOfBasisLeft (Basis.ofVectorSpace Z Ω) x i * d := by
  induction x using TensorProduct.inductionOn with
  | tmul ω e =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, equivFinsuppOfBasisLeft_apply_tmul_apply,
      equivFinsuppOfBasisLeft_apply_tmul_apply, Algebra.smul_mul_assoc]
  | add x y hx hy => rw [add_mul, map_add, map_add, add_apply, add_apply, hx, hy,
      add_mul]

/-- For a division ring `D` with center `Z` and any field `Ω` over `Z`, `Ω ⊗_Z D` is simple. -/
theorem center_tensor_isSimpleRing : IsSimpleRing (Ω ⊗[Z] D) := by
  classical
  let bΩ := Basis.ofVectorSpace Z Ω
  let rep : Ω ⊗[Z] D ≃ₗ[Z] (Basis.ofVectorSpaceIndex Z Ω →₀ D) := equivFinsuppOfBasisLeft bΩ
  have h1 : rep 1 ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ : ∃ i, bΩ.repr 1 i ≠ 0 := by
      by_contra! h'
      exact one_ne_zero (bΩ.repr.injective (Finsupp.ext fun i => by simpa using h' i))
    have := congrArg (fun f => f i) h
    simp only [Algebra.TensorProduct.one_def, rep, equivFinsuppOfBasisLeft_apply_tmul_apply,
      zero_apply] at this
    exact hi ((smul_eq_zero.mp this).resolve_right one_ne_zero)
  have : Nontrivial (Ω ⊗[Z] D) := ⟨⟨1, 0, fun h => h1 (by rw [h, map_zero])⟩⟩
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => or_iff_not_imp_left.mpr fun hI => ?_
  have hex : ∃ n, ∃ x ∈ I, x ≠ 0 ∧ (rep x).support.card = n := by
    by_contra! h
    apply hI
    ext x
    rw [TwoSidedIdeal.mem_bot]
    exact ⟨fun hx => by_contra fun hx0 => h _ x hx hx0 rfl, fun hx => hx ▸ zero_mem I⟩
  obtain ⟨x₀, hx₀I, hx₀, hcard⟩ := Nat.find_spec hex
  have hmin (y : Ω ⊗[Z] D) (hy : y ∈ I) (hy0 : y ≠ 0) : Nat.find hex ≤ (rep y).support.card :=
    Nat.find_min' hex ⟨y, hy, hy0, rfl⟩
  obtain ⟨j₀, hj₀⟩ : (rep x₀).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => hx₀ (rep.injective (h.trans (map_zero rep).symm))
  have hc : rep x₀ j₀ ≠ 0 := Finsupp.mem_support_iff.mp hj₀
  let x₁ := (1 ⊗ₜ (rep x₀ j₀)⁻¹) * x₀
  have hx₁I : x₁ ∈ I := I.mul_mem_left _ _ hx₀I
  have hx₁ (i) : rep x₁ i = (rep x₀ j₀)⁻¹ * rep x₀ i := rep_mul_left _ _ _
  have hsupp : (rep x₁).support = (rep x₀).support := by
    ext i
    simp only [Finsupp.mem_support_iff, hx₁, ne_eq, mul_eq_zero, inv_eq_zero, hc, false_or]
  have hj : rep x₁ j₀ = 1 := by rw [hx₁]; exact inv_mul_cancel₀ hc
  have hcent (i) (d : D) : d * rep x₁ i = rep x₁ i * d := by
    let y := (1 ⊗ₜ d) * x₁ - x₁ * (1 ⊗ₜ d)
    have hyI : y ∈ I := I.sub_mem (I.mul_mem_left _ _ hx₁I) (I.mul_mem_right _ _ hx₁I)
    have hy (k) : rep y k = d * rep x₁ k - rep x₁ k * d := by
      have h₁ := rep_mul_left (Ω := Ω) d x₁ k
      have h₂ := rep_mul_right (Ω := Ω) d x₁ k
      simp only [y, map_sub, sub_apply]
      exact congrArg₂ (· - ·) h₁ h₂
    by_contra hne
    have hy0 : y ≠ 0 := fun h => hne (sub_eq_zero.mp ((hy i).symm.trans (by rw [h, map_zero]; rfl)))
    have hlt : (rep y).support.card < Nat.find hex := by
      rw [← hcard, ← hsupp]
      apply Finset.card_lt_card
      refine ⟨fun k hk => ?_, fun h => ?_⟩
      · rw [Finsupp.mem_support_iff] at hk ⊢
        intro h0
        apply hk
        rw [hy, h0, mul_zero, zero_mul, sub_zero]
      · have hj₁ : j₀ ∈ (rep x₁).support := by rw [hsupp]; exact hj₀
        have := h hj₁
        rw [Finsupp.mem_support_iff, hy, hj, mul_one, one_mul, sub_self] at this
        exact this rfl
    exact absurd (hmin y hyI hy0) (not_le.mpr hlt)
  let z : Basis.ofVectorSpaceIndex Z Ω → Z := fun i =>
    ⟨rep x₁ i, Subring.mem_center_iff.mpr fun d => hcent i d⟩
  let ω : Ω := ∑ i ∈ (rep x₁).support, z i • bΩ i
  have hx₁eq : x₁ = ω ⊗ₜ 1 := by
    rw [← rep.symm_apply_apply x₁]
    change (equivFinsuppOfBasisLeft bΩ).symm (rep x₁) = _
    rw [equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum, sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_tmul, Algebra.smul_def, mul_one]
    rfl
  have hω : ω ≠ 0 := by
    intro h
    rw [h, zero_tmul] at hx₁eq
    have := congrArg (fun x => rep x j₀) hx₁eq
    simp only [hj, map_zero, zero_apply] at this
    exact one_ne_zero this
  have hone : (ω⁻¹ ⊗ₜ (1 : D)) * x₁ = 1 := by
    rw [hx₁eq, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hω, one_mul]
    rfl
  exact I.one_mem_iff.mp (hone ▸ I.mul_mem_left _ _ hx₁I)

end Simple

/-- **Splitting field.** A division ring `E` finite-dimensional over its center `Z` has a field
`Ω ⊇ Z` with `Ω ⊗_Z E ≅ Mat_r(Ω)`; the induced `ι : E → Mat_r(Ω)` is an injective ring
homomorphism sending every central `z` to the scalar matrix of `z`. -/
theorem exists_splitting_embedding (E : Type u) [DivisionRing E]
    [FiniteDimensional (Subring.center E) E] :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra (Subring.center E) Ω) (r : ℕ)
      (_ : Nonempty (Ω ⊗[Subring.center E] E ≃ₐ[Ω] Matrix (Fin r) (Fin r) Ω))
      (ι : E →+* Matrix (Fin r) (Fin r) Ω), Function.Injective ι ∧
        ∀ z : Subring.center E,
          ι z = Matrix.scalar (Fin r) (algebraMap (Subring.center E) Ω z) := by
  let Z := Subring.center E
  let Ω := AlgebraicClosure Z
  have : IsSimpleRing (Ω ⊗[Z] E) := center_tensor_isSimpleRing
  obtain ⟨r, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed Ω (Ω ⊗[Z] E)
  let ι : E →+* Matrix (Fin r) (Fin r) Ω :=
    e.toRingEquiv.toRingHom.comp (Algebra.TensorProduct.includeRight (R := Z) (A := Ω)).toRingHom
  refine ⟨Ω, inferInstance, inferInstance, r, ⟨e⟩, ι, ?_, fun z => ?_⟩
  · exact e.injective.comp
      (Algebra.TensorProduct.includeRight_injective (algebraMap Z Ω).injective)
  · have hz : (Algebra.TensorProduct.includeRight (R := Z) (A := Ω) (z : E)) =
        algebraMap Ω (Ω ⊗[Z] E) (algebraMap Z Ω z) := by
      change (1 : Ω) ⊗ₜ[Z] (z : E) = algebraMap Z Ω z ⊗ₜ 1
      rw [Algebra.algebraMap_eq_smul_one, smul_tmul, Algebra.smul_def, mul_one]
      rfl
    change e (Algebra.TensorProduct.includeRight (z : E)) = _
    rw [hz, AlgEquiv.commutes, Matrix.algebraMap_eq_diagonal]
    rfl

end Counting.UniSquare
