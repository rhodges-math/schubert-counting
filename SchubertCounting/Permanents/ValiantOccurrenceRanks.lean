module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Order.Interval.Finset.Fin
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
public import Batteries.Tactic.SeqFocus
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
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Piecewise
public import Mathlib.Order.RelIso.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-! # Ordered ranks within the fibres of a finite label map -/

@[expose] public section

namespace Permanents

open scoped BigOperators

/-- The number of indices carrying a given label. -/
def fibreCount {m n : ℕ} (label : Fin m → Fin n) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun k => label k = v).card

/-- The fibres of a finite label map partition all occurrence indices. -/
theorem sum_fibreCount {m n : ℕ} (label : Fin m → Fin n) :
    (∑ v, fibreCount label v) = m := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv label)
  simpa only [Fintype.card_sigma, Fintype.card_subtype, fibreCount, Fintype.card_fin] using h

/-- The rank of an index among the preceding indices with the same label. -/
def fibreRank {m n : ℕ} (label : Fin m → Fin n) (j : Fin m) : ℕ :=
  (Finset.univ.filter fun k => k < j ∧ label k = label j).card

/-- Increasing occurrence rank bijects a fibre with the corresponding finite interval. -/
def fibreRankEquiv {m n : ℕ} (label : Fin m → Fin n) (v : Fin n) :
    {j : Fin m // label j = v} ≃ Fin (fibreCount label v) :=
  let S := Finset.univ.filter fun k => label k = v
  (Equiv.subtypeEquivRight (q := fun j => j ∈ S) (fun j => by simp [S])).trans
    (S.orderIsoOfFin rfl).symm.toEquiv

/-- The equivalence returns exactly the count of strictly preceding members of the fibre. -/
theorem fibreRankEquiv_apply {m n : ℕ} (label : Fin m → Fin n) (v : Fin n)
    (j : {j : Fin m // label j = v}) :
    (fibreRankEquiv label v j).val = fibreRank label j.val := by
  let S := Finset.univ.filter fun k => label k = v
  let E := S.orderIsoOfFin rfl
  let jS : S := ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.prop⟩⟩
  let r := E.symm jS
  let lower := Finset.univ.filter fun k : Fin m => k < j.val ∧ label k = label j.val
  have hmap : (Finset.Iio r).map (S.orderEmbOfFin rfl).toEmbedding = lower := by
    ext k
    constructor
    · intro h
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp h
      have hlt : E s < E r := E.strictMono (Finset.mem_Iio.mp hs)
      change E s < E (E.symm jS) at hlt
      rw [E.apply_symm_apply] at hlt
      have hlabel : label (E s).val = v := (Finset.mem_filter.mp (E s).prop).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hlt, hlabel.trans j.prop.symm⟩
    · intro hk
      obtain ⟨_, hlt, hlabel⟩ := Finset.mem_filter.mp hk
      let kS : S := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlabel.trans j.prop⟩⟩
      exact Finset.mem_map.mpr ⟨E.symm kS,
        Finset.mem_Iio.mpr (E.symm.strictMono (show kS < jS from hlt)),
        congrArg Subtype.val (E.apply_symm_apply kS)⟩
  change r.val = lower.card
  rw [← hmap, Finset.card_map, Fin.card_Iio]

/-- A label and the increasing rank in its fibre determine an occurrence uniquely. -/
theorem fibreRank_injective_of_label {m n : ℕ} (label : Fin m → Fin n) {i j : Fin m}
    (hlabel : label i = label j) (hrank : fibreRank label i = fibreRank label j) : i = j := by
  have hfin : fibreRankEquiv label (label i) ⟨i, rfl⟩ =
      fibreRankEquiv label (label i) ⟨j, hlabel.symm⟩ := by
    apply Fin.ext
    simpa only [fibreRankEquiv_apply] using hrank
  exact congrArg Subtype.val ((fibreRankEquiv label (label i)).injective hfin)

end Permanents
