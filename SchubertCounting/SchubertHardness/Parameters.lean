module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring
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
public import Lean.Meta.AppBuilder
public import Lean.Meta.CollectMVars
public import Lean.Meta.DiscrTree.Main
public import Lean.Meta.Hint
public import Lean.Meta.Match.MatcherInfo
public import Lean.Meta.SynthInstance
public import Lean.Meta.Tactic.Assert
public import Lean.Meta.Tactic.Clear
public import Lean.Meta.Tactic.Simp.Attr
public import Lean.Meta.Tactic.Split
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-! # Integer parameters for finite sampling

All precisions and bit lengths are natural-number functions. The source exponent
is the least one satisfying both the mesh inequalities and the description saving.
-/

@[expose] public section

namespace Sandwich

/-- The common real source and target coordinate dimension. -/
abbrev coordinateDimension (n : ℕ) : ℕ := 2 * (n * n)

/-- The maximum-norm derivative bound, (dK_0=10^6d^3). -/
def coverBound (n : ℕ) : ℕ := 10 ^ 6 * coordinateDimension n ^ 3

/-- The integer cap for the balanced Schubert coefficient. -/
def coefficientCap (n : ℕ) : ℕ := coordinateDimension n ^ coordinateDimension n

/-- The minimal number of bits encoding every coefficient-cap slot. -/
def slotBits (n : ℕ) : ℕ := Nat.clog 2 (coefficientCap n)

/-- Common integer coefficient for the three pivot-width bounds. -/
def slabWidthFactor (n : ℕ) : ℕ :=
  8 * coordinateDimension n * (coverBound n + 1) ^ 2

/-- Offset guard bits for a closed interval on the target grid. -/
def compressionOverhead (n : ℕ) : ℕ := Nat.clog 2 (2 * slabWidthFactor n)

/-- Three one-line permutations, with one-based entries in fixed-width fields. -/
def permutationFieldBits (n : ℕ) : ℕ := 3 * n * Nat.clog 2 (n + 1)

/-- The permutation, slot, row, sign, and offset guard fields of a description. -/
def descriptionOverhead (n : ℕ) : ℕ :=
  permutationFieldBits n + slotBits n + Nat.clog 2 (coordinateDimension n) + 1 +
    coordinateDimension n * compressionOverhead n

/-- The least exponent meeting the three dyadic source-mesh restrictions. -/
def meshBasePrecision (n : ℕ) : ℕ :=
  max 5 (max (Nat.clog 2 (100 * n))
    (Nat.clog 2 (1000 * coordinateDimension n * (coverBound n + 1))))

/-- The least exponent satisfying the mesh restrictions and the description bit saving. -/
def sourcePrecision (n s : ℕ) : ℕ :=
  max (meshBasePrecision n) (2 * (s + descriptionOverhead n +
    coordinateDimension n * (Nat.clog 2 (100 * n) - 1)))

/-- The common dyadic approximation and target-pixel exponent. -/
def targetPrecision (n s : ℕ) : ℕ := 3 * sourcePrecision n s

/-- Internal scalar precision for center data on a dyadic mesh. -/
def cubeEvaluationPrecision (n p : ℕ) : ℕ := 3 * p + coordinateDimension n + 4

/-- Component-evaluation guard bits cover derivative row sums and the marker trace. -/
def evaluationPrecision (n s : ℕ) : ℕ := cubeEvaluationPrecision n (sourcePrecision n s)

/-- The shared positive denominator for all exact cube-predicate scalar inputs. -/
def predicateDenominator (n s : ℕ) : ℕ := 2 ^ (targetPrecision n s + sourcePrecision n s + 3)

/-- The source half-mesh numerator at the common predicate denominator. -/
def predicateRadiusNum (n s : ℕ) : ℕ := 2 ^ (targetPrecision n s + 2)

/-- The exact affine-error numerator at the common predicate denominator. -/
def predicateErrorNum (n s : ℕ) : ℕ :=
  coverBound n * 2 ^ (targetPrecision n s - sourcePrecision n s + 1)

/-- The full-mesh conditioning-budget numerator at the common predicate denominator. -/
def predicateGoodNum (n s : ℕ) : ℕ :=
  2 ^ (sourcePrecision n s + 3) + coverBound n * 2 ^ (targetPrecision n s + 3)

/-- The exact number of target-grid seed bits. -/
def seedLength (n s : ℕ) : ℕ :=
  coordinateDimension n * (targetPrecision n s - (Nat.clog 2 (100 * n) - 1))

/-- A common witness contains a source cube index and one multiplicity slot. -/
def witnessLength (n s : ℕ) : ℕ :=
  coordinateDimension n * sourcePrecision n s + slotBits n

end Sandwich
