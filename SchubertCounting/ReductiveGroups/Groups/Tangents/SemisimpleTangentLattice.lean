module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.GroupTheory.Subgroup.Saturated
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Equiv.TypeTags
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
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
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
# Semisimple Tangent Lattice

The integral relations among eigenvalues of a diagonal tangent matrix.
Their quotient lattice has no torsion in characteristic zero. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

universe u
variable {K ι : Type u} [Field K] [CharZero K]

/-- Additive weight of a Laurent monomial under the diagonal derivation
whose eigenvalues are `eigenvalue`. -/
def diagonalTangentWeight (eigenvalue : ι → K) : (ι →₀ ℤ) →+ K :=
  (Finsupp.linearCombination ℤ eigenvalue).toAddMonoidHom

omit [CharZero K] in
/-- The equality is

```lean
diagonalTangentWeight eigenvalue (Finsupp.single i z) = z • eigenvalue i
```
-/
@[simp] theorem diagonalTangentWeight_single (eigenvalue : ι → K) (i : ι) (z : ℤ) :
    diagonalTangentWeight eigenvalue (Finsupp.single i z) = z • eigenvalue i := by
  simp [diagonalTangentWeight]

/-- Every homomorphism from a character group to a torsion-free group kills
the character group's torsion. -/
theorem torsion_le_ker_of_torsionFree
    {M N : Type*} [CommGroup M] [CommGroup N] [IsMulTorsionFree N]
    (f : M →* N) : CommGroup.torsion M ≤ f.ker := by
  intro m hm
  have hm' : f m ∈ CommGroup.torsion N := (CommGroup.le_comap_torsion f) hm
  rw [CommGroup.isMulTorsionFree_iff_torsion_eq_bot.mp inferInstance] at hm'
  simpa using hm'

/-- Universal factorization of a character homomorphism through the
torsion-free quotient. -/
def torsionFreeFactor
    {M N : Type*} [CommGroup M] [CommGroup N] [IsMulTorsionFree N]
    (f : M →* N) : (M ⧸ CommGroup.torsion M) →* N :=
  QuotientGroup.lift (CommGroup.torsion M) f (torsion_le_ker_of_torsionFree f)

/-- The equality is

```lean
torsionFreeFactor f (QuotientGroup.mk m) = f m
```
-/
@[simp] theorem torsionFreeFactor_mk
    {M N : Type*} [CommGroup M] [CommGroup N] [IsMulTorsionFree N]
    (f : M →* N) (m : M) :
    torsionFreeFactor f (QuotientGroup.mk m) = f m := by
  rfl

/-- A finitely generated character group modulo torsion is (noncanonically)
the character lattice of a finite-rank split torus. -/
theorem TorsionFreeCharacterGroup.exists_finLattice
    (M : Type u) [CommGroup M] [Group.FG M] :
    ∃ r : ℕ, Nonempty
      ((M ⧸ CommGroup.torsion M) ≃* Multiplicative (Fin r →₀ ℤ)) := by
  have hfinite : Module.Finite ℤ (Additive (M ⧸ CommGroup.torsion M)) :=
    Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_mul_fg.mpr inferInstance)
  obtain ⟨r, b⟩ :=
    Module.basisOfFiniteTypeTorsionFree' (R := ℤ)
      (M := Additive (M ⧸ CommGroup.torsion M))
  exact ⟨r, ⟨(MulEquiv.multiplicativeAdditive
    (M ⧸ CommGroup.torsion M)).symm.trans
      (AddEquiv.toMultiplicative b.repr.toAddEquiv)⟩⟩

end ReductiveGroups
