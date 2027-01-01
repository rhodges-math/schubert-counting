module

public import SchubertCounting.Encodings.Encoding
public import Complexitylib.Classes.P
public import Complexitylib.Classes.PCP.Internal.DataScan
public import Complexitylib.Classes.Containments.Internal.BinArith
public import Aesop.Constants
public import Aesop.Exception
public import Aesop.Forward.State.ApplyGoalDiff
public import Aesop.Script.OptimizeSyntax
public import Aesop.Script.StructureDynamic
public import Aesop.Script.StructureStatic
public import Aesop.Script.UScriptToSScript
public import Aesop.Search.Expansion.Simp
public import Aesop.Search.Queue
public import Aesop.Tree.Free
public import Aesop.Tree.Stats
public import Batteries.Data.List.Count
public import Batteries.Lean.HashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Complexitylib.Classes.P.DataEncode.Internal.Write
public import Complexitylib.Classes.P.Iterate.Internal
public import Complexitylib.Classes.P.NatCodes.Internal
public import Complexitylib.Classes.P.Range.Internal
public import Complexitylib.Classes.P.StringAccess.Internal
public import Complexitylib.Classes.P.Unary.Internal.Basic
public import Complexitylib.Classes.P.Unary.Internal.Bounded
public import Complexitylib.Classes.P.Unary.Internal.Log
public import Complexitylib.Models.TuringMachine.Registers.Horner
public import Complexitylib.Models.TuringMachine.Registers.InputLen
public import Complexitylib.Models.TuringMachine.Subroutines.CopyOutput
public import Lean.Compiler.IR.CompilerM
public import Lean.Elab.ConfigEval.Commands
public import Lean.Elab.ConfigEval.DeriveEvalExpr
public import Lean.Elab.ConfigEval.DeriveEvalTerm
public import Lean.Elab.ConfigEval.MetaInstances
public import Lean.ExtraModUses
public import Lean.Meta.CompletionName
public import Lean.Meta.Tactic.Simp.Rewrite
public import Lean.Meta.Transform
public import Lean.Parser.Term.Basic
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# Reading binary list encodings

Polynomial-time operations read the children and binary digits of serialized data trees.
-/

@[expose] public section

namespace Encodings

open Complexity

noncomputable section


/-! ### Encoded lists -/

/-- An encoded list without its outer brackets. -/
def innerStr (s : List Bool) : List Bool := (s.drop 1).take (s.length - 2)

/-- Removing the two enclosing brackets is polynomial-time. -/
theorem innerStr_mem_FP {S : List Bool → List Bool} (hS : S ∈ FP) :
    (fun z => innerStr (S z)) ∈ FP :=
  take_mem_FP (drop_mem_FP hS (UnaryFn.const 1))
    (UnaryFn.sub (UnaryFn.length hS) (UnaryFn.const 2))

/-- The encoding of the `i`-th entry of an encoded list; empty past its end. -/
def childStr (i : ℕ) (s : List Bool) : List Bool :=
  DataScan.childOf DataScan.scanPoly (DataScan.scanArg i (innerStr s))

/-- An indexed child of an encoded list is accessible in polynomial time. -/
theorem childStr_mem_FP {I : List Bool → ℕ} {S : List Bool → List Bool} (hI : UnaryFn I)
    (hS : S ∈ FP) : (fun z => childStr (I z) (S z)) ∈ FP := by
  have h := DataScan.scanArg_mem_FP (UnaryFn.mem_FP hI) (innerStr_mem_FP hS)
  refine mem_FP_of_eq (mem_FP_comp h (DataScan.childOf_mem_FP DataScan.scanPoly)) fun z => ?_
  simp only [Function.comp_apply, List.length_replicate, childStr]

/-- Reading a child of a serialized data list returns its serialized entry. -/
theorem childStr_toBits (i : ℕ) (xs : List Data) :
    childStr i (Data.l xs).toBits = ((xs[i]?).map Data.toBits).getD [] := by
  rw [childStr, innerStr, DataScan.inner_toBits, DataScan.child_flatten]

/-- An empty bitstring has no encoded children. -/
theorem childStr_nil (i : ℕ) : childStr i [] = [] := by
  have h := DataScan.child_flatten i []
  simp only [List.map_nil, List.flatten_nil, List.getElem?_nil, Option.map_none,
    Option.getD_none] at h
  simpa [childStr, innerStr] using h

/-- The number of entries of an encoded list. -/
def childNum (s : List Bool) : ℕ :=
  (DataScan.childCount DataScan.scanPoly (DataScan.scanArg 0 (innerStr s))).length

/-- The number of children in an encoded list is polynomial-time in unary. -/
theorem childNum_unary {S : List Bool → List Bool} (hS : S ∈ FP) :
    UnaryFn fun z => childNum (S z) := by
  have h := DataScan.scanArg_mem_FP (UnaryFn.mem_FP (UnaryFn.const 0)) (innerStr_mem_FP hS)
  refine UnaryFn.of_eq (UnaryFn.length (mem_FP_comp h
    (DataScan.childCount_mem_FP DataScan.scanPoly))) fun z => ?_
  simp only [Function.comp_apply, List.length_replicate, childNum]

/-- Counting children of a serialized data list gives the list length. -/
theorem childNum_toBits (xs : List Data) : childNum (Data.l xs).toBits = xs.length := by
  rw [childNum, innerStr, DataScan.inner_toBits, DataScan.childCount_flatten,
    List.length_replicate]

/-- An encoded list child is its entry encoding, or empty past the end. -/
theorem childStr_bitstringEncode {α : Type} [DataEncode α] (L : List α) (i : ℕ) :
    childStr i (DataEncode.bitstringEncode L) =
      ((L[i]?).map DataEncode.bitstringEncode).getD [] := by
  rw [show DataEncode.bitstringEncode L = (Data.l (L.map DataEncode.encode)).toBits from rfl,
    childStr_toBits, List.getElem?_map, Option.map_map]
  rfl

/-- Counting entries in an encoded list gives its length. -/
theorem childNum_bitstringEncode {α : Type} [DataEncode α] (L : List α) :
    childNum (DataEncode.bitstringEncode L) = L.length := by
  rw [show DataEncode.bitstringEncode L = (Data.l (L.map DataEncode.encode)).toBits from rfl,
    childNum_toBits, List.length_map]

/-! ### Encoded natural numbers -/

/-- Binary digit `j` of an encoded natural number: its `j`-th child encodes a one with four
symbols and a zero with two. -/
def bitAt (j : ℕ) (s : List Bool) : Bool := decide (2 < (childStr j s).length)

/-- The `W` lowest binary digits, least significant first, of an encoded natural number. -/
def numBits (W : ℕ) (s : List Bool) : List Bool := (List.range W).map fun j => bitAt j s


/-- Reading a polynomially bounded number of binary digits is polynomial-time. -/
theorem numBits_mem_FP {W : List Bool → ℕ} {S : List Bool → List Bool} (hW : UnaryFn W)
    (hS : S ∈ FP) : (fun z => numBits (W z) (S z)) ∈ FP := by
  have hp : FPPred fun w => 2 < (childStr (pairSnd w).length (S (pairFst w))).length :=
    FPPred.lt (UnaryFn.const 2)
      (UnaryFn.length (childStr_mem_FP UnaryFn.index (mem_FP_comp pairFst_mem_FP hS)))
  exact bitwise_mem_FP (len := W) (b := fun x j => bitAt j (S x)) (UnaryFn.mem_FP hW)
    (FPPred.flag_mem_FP hp) fun x i => by simp [bitAt]

/-- Reading a digit from an encoded natural number returns its binary digit. -/
theorem bitAt_bitstringEncode (x j : ℕ) :
    bitAt j (DataEncode.bitstringEncode x) = x.bits.getD j false := by
  rw [show DataEncode.bitstringEncode x = DataEncode.bitstringEncode x.bits from rfl, bitAt,
    childStr_bitstringEncode, List.getD_eq_getElem?_getD]
  cases x.bits[j]? with
  | none => rfl
  | some b => cases b <;> simp [length_bitstringEncode_bool]

/-- An absent encoded natural number has every digit read as false. -/
theorem bitAt_nil (j : ℕ) : bitAt j [] = false := by
  simp [bitAt, childStr_nil]

/-- Padding a binary word with high zero digits preserves its value. -/
theorem binValLE_map_range_getD :
    ∀ (l : List Bool) (W : ℕ), l.length ≤ W →
      binValLE ((List.range W).map fun j => l.getD j false) = binValLE l
  | [], W, _ => by
    have : ((List.range W).map fun j => ([] : List Bool).getD j false) =
        List.replicate W false := by
      apply List.ext_getElem <;> simp
    rw [this, binValLE_replicate_false]
    rfl
  | b :: l, W, h => by
    obtain ⟨W, rfl⟩ : ∃ W', W = W' + 1 := ⟨W - 1, by simp at h; omega⟩
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, binValLE_cons, binValLE_cons]
    have ih := binValLE_map_range_getD l W (by simp at h; omega)
    have hf : ((fun j => (b :: l).getD j false) ∘ Nat.succ) = fun j => l.getD j false := by
      funext j
      simp
    rw [hf, ih]
    simp

/-- Reading all significant digits recovers the encoded natural number. -/
theorem binValLE_numBits_bitstringEncode {W x : ℕ} (hx : x.size ≤ W) :
    binValLE (numBits W (DataEncode.bitstringEncode x)) = x := by
  have h : numBits W (DataEncode.bitstringEncode x) =
      (List.range W).map fun j => x.bits.getD j false := by
    simp only [numBits, bitAt_bitstringEncode]
  rw [h, binValLE_map_range_getD _ _ (by rw [Nat.size_eq_bits_len]; exact hx), binValLE_bits]

/-- Reading digits from an empty encoding gives zero. -/
theorem binValLE_numBits_nil (W : ℕ) : binValLE (numBits W []) = 0 := by
  have : numBits W [] = List.replicate W false := by
    apply List.ext_getElem <;> simp [numBits, bitAt_nil]
  rw [this, binValLE_replicate_false]

/-- The value of an entry of an encoded list of numbers. -/
theorem binValLE_numBits_childStr {W : ℕ} (L : List ℕ) (i : ℕ) (hL : ∀ x ∈ L, x.size ≤ W) :
    binValLE (numBits W (childStr i (DataEncode.bitstringEncode L))) = L.getD i 0 := by
  rw [childStr_bitstringEncode, List.getD_eq_getElem?_getD]
  cases h : L[i]? with
  | none => exact binValLE_numBits_nil W
  | some x =>
    exact binValLE_numBits_bitstringEncode (hL x (List.mem_of_getElem? h))

end

end Encodings
