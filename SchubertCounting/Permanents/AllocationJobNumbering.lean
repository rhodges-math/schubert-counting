module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Lean.Elab.Tactic.Omega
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
public import Mathlib.Algebra.Order.Monoid.OrderDual
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-! # Prefix formulas for the canonical numbering of labelled copies

Mathlib's `finSigmaFinEquiv` numbers copies by increasing site and then
increasing copy index. Its prefix can also be written as a sum over all
sites. The inverse index lies in a unique nonempty prefix interval, even
when some site weights vanish.
-/

@[expose] public section

namespace Permanents

open scoped BigOperators

/-- The total weight of the sites strictly before a natural cut. -/
def allocationJobPrefix {M : ℕ} (weight : Fin M → ℕ) (cut : ℕ) : ℕ :=
  ∑ site : Fin M, if site.val < cut then weight site else 0

/-- The prefix contains exactly the finite initial segment used by `finSigmaFinEquiv`. -/
theorem allocationJobPrefix_eq_sum {M : ℕ} (weight : Fin M → ℕ) (site : Fin M) :
    allocationJobPrefix weight site.val =
      ∑ j : Fin site.val, weight (Fin.castLE site.is_lt.le j) := by
  classical
  unfold allocationJobPrefix
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ => Fin.castLE site.is_lt.le j) ?_ ?_ ?_ ?_
  · intro j _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE]
    exact j.is_lt
  · intro a _ b _ hab
    apply Fin.ext
    exact congrArg (fun k : Fin M => k.val) hab
  · intro j hj
    have hlt : j.val < site.val := (Finset.mem_filter.mp hj).2
    refine ⟨⟨j.val, hlt⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext rfl
  · intro j _
    rfl

/-- Enlarging the cut can only enlarge the nonnegative prefix weight. -/
theorem allocationJobPrefix_mono {M : ℕ} (weight : Fin M → ℕ) :
    Monotone (allocationJobPrefix weight) := by
  intro a b hab
  apply Finset.sum_le_sum
  intro site _
  by_cases hsite : site.val < a
  · have hsite' : site.val < b := lt_of_lt_of_le hsite hab
    simp only [hsite, hsite', ite_true, le_refl]
  · rw [ite_eq_right hsite]
    exact Nat.zero_le _

/-- Passing one site adds precisely the weight of that site. -/
theorem allocationJobPrefix_succ {M : ℕ} (weight : Fin M → ℕ) (site : Fin M) :
    allocationJobPrefix weight (site.val + 1) =
      allocationJobPrefix weight site.val + weight site := by
  have hterm (j : Fin M) :
      (if j.val < site.val + 1 then weight j else 0) =
        (if j.val < site.val then weight j else 0) + if j = site then weight site else 0 := by
    by_cases heq : j = site
    · subst j
      simp only [Nat.lt_succ_self, ite_true, lt_self_iff_false, ite_false, zero_add]
    · have hval : j.val ≠ site.val := fun h => heq (Fin.ext h)
      have hlt : j.val < site.val + 1 ↔ j.val < site.val := by omega
      simp only [heq, ite_false, add_zero]
      exact ite_congr (propext hlt) (fun _ => rfl) (fun _ => rfl)
  unfold allocationJobPrefix
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The canonical sigma-to-finite numbering is the site prefix plus the copy index. -/
theorem finSigmaFinEquiv_prefix {M : ℕ} (weight : Fin M → ℕ)
    (job : Σ site : Fin M, Fin (weight site)) :
    (finSigmaFinEquiv job).val = allocationJobPrefix weight job.1.val + job.2.val := by
  rw [finSigmaFinEquiv_apply, allocationJobPrefix_eq_sum]

/-- The inverse numbering selects the prefix interval containing the ordinal. -/
theorem finSigmaFinEquiv_block {M : ℕ} (weight : Fin M → ℕ)
    (index : Fin (∑ site, weight site)) :
    let job := (finSigmaFinEquiv (n := weight)).symm index
    allocationJobPrefix weight job.1.val ≤ index.val ∧
      index.val < allocationJobPrefix weight (job.1.val + 1) := by
  let job := (finSigmaFinEquiv (n := weight)).symm index
  have hindex : allocationJobPrefix weight job.1.val + job.2.val = index.val := by
    rw [← finSigmaFinEquiv_prefix]
    exact congrArg Fin.val (finSigmaFinEquiv.apply_symm_apply index)
  have hcopy := job.2.is_lt
  have hnext := allocationJobPrefix_succ weight job.1
  dsimp only
  change allocationJobPrefix weight job.1.val ≤ index.val ∧
    index.val < allocationJobPrefix weight (job.1.val + 1)
  omega

/-- Two prefix intervals containing the same natural ordinal have the same site. -/
theorem allocationJobPrefix_unique {M : ℕ} (weight : Fin M → ℕ) {i j : Fin M} {index : ℕ}
    (hi : allocationJobPrefix weight i.val ≤ index ∧
      index < allocationJobPrefix weight (i.val + 1))
    (hj : allocationJobPrefix weight j.val ≤ index ∧
      index < allocationJobPrefix weight (j.val + 1)) : i = j := by
  by_contra hne
  have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hij | hji
  · have hmono := allocationJobPrefix_mono weight (show i.val + 1 ≤ j.val by omega)
    omega
  · have hmono := allocationJobPrefix_mono weight (show j.val + 1 ≤ i.val by omega)
    omega

/-- The total natural containing-block sum reads the site of the canonical inverse numbering. -/
theorem finSigmaFinEquiv_block_sum {M : ℕ} (weight : Fin M → ℕ)
    (index : Fin (∑ site, weight site)) :
    (∑ site : Fin M, if allocationJobPrefix weight site.val ≤ index.val ∧
        index.val < allocationJobPrefix weight (site.val + 1) then site.val else 0) =
      ((finSigmaFinEquiv (n := weight)).symm index).1.val := by
  classical
  let job := (finSigmaFinEquiv (n := weight)).symm index
  have hj := finSigmaFinEquiv_block weight index
  rw [Finset.sum_eq_single job.1]
  · exact ite_eq_left hj
  · intro site _ hne
    apply ite_eq_right
    intro hsite
    exact hne (allocationJobPrefix_unique weight hsite hj)
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

end Permanents
