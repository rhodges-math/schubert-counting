module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Pi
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
public import Batteries.Data.List.Pairwise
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
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Assembling `D R_g D* = 𝒦` from its parts

The proof of the differential identity computes the form `B(φ, ψ) = ⟨φ, D R_g D* ψ⟩` in pieces and
compares it with `C(φ, ψ) = ⟨φ, 𝒦 ψ⟩`. The positions of the output list `Q` fall into three classes:
the shear parameters `x, y` of the pair (`X`), the diagonal factor `τ`, and the third chart `ζ`. The
pieces are:

* the symmetric sums agree (`B + Bᵀ = Γ Γ* = C + Cᵀ`);
* the alternating parts agree on `X × X` (the pair) and on `ζ × ζ` (the third flag);
* the blocks with covector in `τ` or `ζ` against `X` agree (the mixed blocks);
* the blocks against `τ` agree (the diagonal factor).

`form_eq_of_parts` shows that these determine the form, when `2` is invertible: the difference
`B - C` is alternating by the first item, vanishes on `X × X` and `ζ × ζ` since its alternating
part does, and vanishes on the remaining blocks by the last two items and alternation.
-/

@[expose] public section

namespace Counting

variable {ι V K : Type*} [AddCommGroup V] [Field K]

/-- The restriction of a list to a set of positions. -/
def restrictTo [Zero V] (S : ι → Prop) [DecidablePred S] (φ : ι → V) : ι → V :=
  fun i => if S i then φ i else 0

/-- A list is supported on a set of positions. -/
def SupportedOn [Zero V] (S : ι → Prop) (φ : ι → V) : Prop := ∀ i, ¬ S i → φ i = 0

omit [AddCommGroup V] in
/-- The restriction is supported on the set. -/
theorem supportedOn_restrictTo [Zero V] (S : ι → Prop) [DecidablePred S] (φ : ι → V) :
    SupportedOn S (restrictTo S φ) := fun i hi => by simp [restrictTo, hi]

/-- A list is the sum of its restrictions to three classes partitioning the positions. -/
theorem restrictTo_add_add (X Tau Z : ι → Prop) [DecidablePred X] [DecidablePred Tau]
    [DecidablePred Z] (hpart : ∀ i, (X i ∧ ¬ Tau i ∧ ¬ Z i) ∨ (¬ X i ∧ Tau i ∧ ¬ Z i) ∨
      (¬ X i ∧ ¬ Tau i ∧ Z i)) (φ : ι → V) :
    restrictTo X φ + restrictTo Tau φ + restrictTo Z φ = φ := by
  funext i
  rcases hpart i with h | h | h <;> simp [restrictTo, h]

/-- A form that is additive in each argument. -/
structure IsBiadditive (B : (ι → V) → (ι → V) → K) : Prop where
  add_left : ∀ φ φ' ψ, B (φ + φ') ψ = B φ ψ + B φ' ψ
  add_right : ∀ φ ψ ψ', B φ (ψ + ψ') = B φ ψ + B φ ψ'

/-- **The assembly at the end of the proof of the differential identity `D R_g D* = 𝒦`.** Two
biadditive forms `B, C` on lists indexed by positions partitioned into `X, τ, Z` agree, provided
`2 ≠ 0` and: their symmetric sums agree; their alternating parts agree on `X × X` and on `Z × Z`;
they agree on covectors supported on `Z` against `X`; and they agree against `τ`. -/
theorem form_eq_of_parts (h2 : (2 : K) ≠ 0) (X Tau Z : ι → Prop) [DecidablePred X]
    [DecidablePred Tau] [DecidablePred Z]
    (hpart : ∀ i, (X i ∧ ¬ Tau i ∧ ¬ Z i) ∨ (¬ X i ∧ Tau i ∧ ¬ Z i) ∨ (¬ X i ∧ ¬ Tau i ∧ Z i))
    {B C : (ι → V) → (ι → V) → K} (hB : IsBiadditive B) (hC : IsBiadditive C)
    (hsym : ∀ φ ψ, B φ ψ + B ψ φ = C φ ψ + C ψ φ)
    (haltX : ∀ φ ψ, SupportedOn X φ → SupportedOn X ψ → B φ ψ - B ψ φ = C φ ψ - C ψ φ)
    (haltZ : ∀ φ ψ, SupportedOn Z φ → SupportedOn Z ψ → B φ ψ - B ψ φ = C φ ψ - C ψ φ)
    (hmix : ∀ φ ψ, SupportedOn Z φ → SupportedOn X ψ → B φ ψ = C φ ψ)
    (htau : ∀ φ ψ, SupportedOn Tau ψ → B φ ψ = C φ ψ) (φ ψ : ι → V) : B φ ψ = C φ ψ := by
  set Δ : (ι → V) → (ι → V) → K := fun φ ψ => B φ ψ - C φ ψ with hΔ
  have hl : ∀ φ φ' ψ, Δ (φ + φ') ψ = Δ φ ψ + Δ φ' ψ := fun φ φ' ψ => by
    simp only [hΔ, hB.add_left, hC.add_left]; ring
  have hr : ∀ φ ψ ψ', Δ φ (ψ + ψ') = Δ φ ψ + Δ φ ψ' := fun φ ψ ψ' => by
    simp only [hΔ, hB.add_right, hC.add_right]; ring
  have hanti : ∀ φ ψ, Δ ψ φ = -Δ φ ψ := fun φ ψ => by
    have := hsym φ ψ
    simp only [hΔ]; linear_combination this
  have hsame : ∀ S : ι → Prop, (∀ φ ψ, SupportedOn S φ → SupportedOn S ψ →
      B φ ψ - B ψ φ = C φ ψ - C ψ φ) → ∀ φ ψ, SupportedOn S φ → SupportedOn S ψ →
      Δ φ ψ = 0 := by
    intro S hS φ ψ hφ hψ
    have e1 := hS φ ψ hφ hψ
    have e2 := hsym φ ψ
    have : (2 : K) * Δ φ ψ = 0 := by simp only [hΔ]; linear_combination e1 + e2
    exact (mul_eq_zero.mp this).resolve_left h2
  have htau' : ∀ φ ψ, SupportedOn Tau ψ → Δ φ ψ = 0 := fun φ ψ hψ => by
    simp only [hΔ, htau φ ψ hψ, sub_self]
  have hmix' : ∀ φ ψ, SupportedOn Z φ → SupportedOn X ψ → Δ φ ψ = 0 :=
    fun φ ψ hφ hψ => by simp only [hΔ, hmix φ ψ hφ hψ, sub_self]
  have key : Δ φ ψ = 0 := by
    rw [← restrictTo_add_add X Tau Z hpart φ, ← restrictTo_add_add X Tau Z hpart ψ]
    set φX := restrictTo X φ
    set φT := restrictTo Tau φ
    set φZ := restrictTo Z φ
    set ψX := restrictTo X ψ
    set ψT := restrictTo Tau ψ
    set ψZ := restrictTo Z ψ
    have sφX : SupportedOn X φX := supportedOn_restrictTo _ _
    have sφT : SupportedOn Tau φT := supportedOn_restrictTo _ _
    have sφZ : SupportedOn Z φZ := supportedOn_restrictTo _ _
    have sψX : SupportedOn X ψX := supportedOn_restrictTo _ _
    have sψT : SupportedOn Tau ψT := supportedOn_restrictTo _ _
    have sψZ : SupportedOn Z ψZ := supportedOn_restrictTo _ _
    have e1 : Δ φX ψX = 0 := hsame X haltX φX ψX sφX sψX
    have e2 : Δ φX ψT = 0 := htau' φX ψT sψT
    have e3 : Δ φX ψZ = 0 := by rw [← neg_eq_zero, ← hanti]; exact hmix' ψZ φX sψZ sφX
    have e4 : Δ φT ψX = 0 := by rw [← neg_eq_zero, ← hanti]; exact htau' ψX φT sφT
    have e5 : Δ φT ψT = 0 := htau' φT ψT sψT
    have e6 : Δ φT ψZ = 0 := by rw [← neg_eq_zero, ← hanti]; exact htau' ψZ φT sφT
    have e7 : Δ φZ ψX = 0 := hmix' φZ ψX sφZ sψX
    have e8 : Δ φZ ψT = 0 := htau' φZ ψT sψT
    have e9 : Δ φZ ψZ = 0 := hsame Z haltZ φZ ψZ sφZ sψZ
    simp only [hl, hr, e1, e2, e3, e4, e5, e6, e7, e8, e9, add_zero]
  simpa [hΔ, sub_eq_zero] using key

end Counting
