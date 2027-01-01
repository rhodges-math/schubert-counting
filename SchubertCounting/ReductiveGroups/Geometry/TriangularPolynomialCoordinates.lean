module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.MvPolynomial.Eval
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
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Transform
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Triangular Polynomial Coordinates

Polynomial inversion for finite strictly degree-triangular coordinate changes. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

open MvPolynomial

variable {ι K : Type*} [Fintype ι] [CommRing K]

omit [Fintype ι] in
private theorem aeval_eq_of_vars_eq
    {A : Type*} [CommRing A] [Algebra K A]
    (p : MvPolynomial ι K) (f g : ι → A)
    (h : ∀ i ∈ p.vars, f i = g i) : aeval f p = aeval g p := by
  simp only [aeval_eq_eval₂Hom]
  exact eval₂Hom_congr' rfl (fun i hi _ => h i hi) rfl

/-- Finite simultaneous substitution approximations for the inverse of a
strictly triangular polynomial coordinate change. -/
def triangularInverseStage (q : ι → MvPolynomial ι K) :
    ℕ → ι → MvPolynomial ι K
  | 0, i => X i
  | m + 1, i => X i - aeval (triangularInverseStage q m) (q i)

omit [Fintype ι] in
private theorem triangularInverseStage_stable
    (d : ι → ℕ) (q : ι → MvPolynomial ι K)
    (hq : ∀ i j, j ∈ (q i).vars → d j < d i) :
    ∀ m i, d i < m →
      triangularInverseStage q (m + 1) i = triangularInverseStage q m i := by
  intro m
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
      intro i hi
      simp only [triangularInverseStage]
      congr 1
      apply aeval_eq_of_vars_eq
      intro j hj
      exact ih j (lt_of_lt_of_le (hq i j hj) (Nat.lt_succ_iff.mp hi))

/-- The polynomial inverse coordinates obtained after all degrees stabilize. -/
def triangularInverseCoordinates (d : ι → ℕ)
    (q : ι → MvPolynomial ι K) : ι → MvPolynomial ι K :=
  triangularInverseStage q ((Finset.univ.sup d) + 1)

private theorem triangularInverseCoordinates_fixed
    (d : ι → ℕ) (q : ι → MvPolynomial ι K)
    (hq : ∀ i j, j ∈ (q i).vars → d j < d i) (i : ι) :
    triangularInverseCoordinates d q i =
      X i - aeval (triangularInverseCoordinates d q) (q i) := by
  let N := Finset.univ.sup d + 1
  have hi : d i < N := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  have hs := triangularInverseStage_stable d q hq N i hi
  change triangularInverseStage q N i =
    X i - aeval (triangularInverseStage q N) (q i)
  simpa only [triangularInverseStage] using hs.symm

/-- The explicit inverse substitution undoes the forward triangular
coordinates on every generator. -/
theorem triangularInverse_left
    (d : ι → ℕ) (q : ι → MvPolynomial ι K)
    (hq : ∀ i j, j ∈ (q i).vars → d j < d i) (i : ι) :
    aeval (triangularInverseCoordinates d q) (X i + q i) = X i := by
  simp only [map_add, aeval_X]
  have h := triangularInverseCoordinates_fixed d q hq i
  rw [h]
  abel

/-- Forward substitution also undoes the explicit inverse on every
generator, by induction on the strict degree. -/
theorem triangularInverse_right
    (d : ι → ℕ) (q : ι → MvPolynomial ι K)
    (hq : ∀ i j, j ∈ (q i).vars → d j < d i) (i : ι) :
    aeval (fun j => X j + q j) (triangularInverseCoordinates d q i) = X i := by
  let F : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
    aeval (fun j => X j + q j)
  have aux : ∀ n (i : ι), d i = n →
      F (triangularInverseCoordinates d q i) = X i := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro i hi
        have hfix := triangularInverseCoordinates_fixed d q hq i
        have hvars : aeval (fun j => F (triangularInverseCoordinates d q j)) (q i) =
            q i := by
          calc
            _ = aeval (fun j : ι => X j) (q i) := by
              apply aeval_eq_of_vars_eq
              intro j hj
              exact ih (d j) (hi ▸ hq i j hj) j rfl
            _ = q i := aeval_X_left_apply _
        have hcomp := MvPolynomial.comp_aeval_apply
          (triangularInverseCoordinates d q) F (q i)
        have hmap := congrArg F hfix
        simp only [map_sub, hcomp, hvars] at hmap
        dsimp [F] at hmap ⊢
        simpa only [aeval_X, add_sub_cancel_right] using hmap
  exact aux (d i) i rfl

/-- A finite strictly degree-triangular polynomial coordinate change is
an algebra automorphism, including the empty index type and degree zero. -/
def triangularPolynomialAlgEquiv
    (d : ι → ℕ) (q : ι → MvPolynomial ι K)
    (hq : ∀ i j, j ∈ (q i).vars → d j < d i) :
    MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
  AlgEquiv.ofAlgHom (aeval (fun i => X i + q i))
    (aeval (triangularInverseCoordinates d q))
    (MvPolynomial.algHom_ext fun i => by
      simpa only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply] using
        triangularInverse_right d q hq i)
    (MvPolynomial.algHom_ext fun i => by
      simpa only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply] using
        triangularInverse_left d q hq i)

end ReductiveGroups
