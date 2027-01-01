module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.Abel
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
# The infinitesimal diagonal action and the form `𝒦`

Blocks are `Mat_h(R)` over a commutative ring `R`. Lists of blocks indexed by a finite type `ι`
are paired by `⟨f, g⟩ = ∑ i, tr (f_i g_i)` (`lpair`). `Ad_q l = q l q⁻¹` (`adConj`) has adjoint
`Ad_{q⁻¹}` (`trace_adConj_mul`).

A row of the infinitesimal diagonal action is `w ↦ w_c - Ad_q (w_p)` for two distinct
indices `c ≠ p` of the block diagonal pair `(l, r)` and an invertible block `q` (`DiagRow`).
For the charts, `c, p` are the two ends of a root of `x` or `ζ` in the left component, of a root of
`y` in the right component, and `n - 1 - j` (left), `j` (right) for `τ_j`. For a list of rows:

* `diagAct rows` is `Γ`, `diagActAdj rows` is `Γ*` (`lpair_diagAct`);
* `Γ_i Γ_i* = 2 I` (`diagBlock_self`);
* `kForm rows` is `𝒦`: upper unitriangular in the order of `ι`, with `(i, j)` block `Γ_i Γ_j*`
  for `i < j`; `kFormAdj rows` is its adjoint (`lpair_kForm`), and `𝒦 + 𝒦* = Γ Γ*`
  (`kForm_add_kFormAdj`).

The rows come from right logarithmic variations `δq q⁻¹` (`rlog`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {R : Type*} [CommRing R] {h : ℕ}

/-- The pairing `⟨f, g⟩ = ∑ i, tr (f_i g_i)` of lists of blocks. -/
def lpair {ι : Type*} [Fintype ι] (f g : ι → Matrix (Fin h) (Fin h) R) : R :=
  ∑ i, (f i * g i).trace

/-- `Ad_q l = q l q⁻¹`. -/
def adConj (q : (Matrix (Fin h) (Fin h) R)ˣ) : Matrix (Fin h) (Fin h) R →+ Matrix (Fin h) (Fin h) R
    where
  toFun l := (q : Matrix (Fin h) (Fin h) R) * l * (↑(q⁻¹) : Matrix (Fin h) (Fin h) R)
  map_zero' := by simp
  map_add' a b := by simp [Matrix.mul_add, Matrix.add_mul]

/-- The value of `Ad_q`. -/
theorem adConj_apply (q : (Matrix (Fin h) (Fin h) R)ˣ) (l : Matrix (Fin h) (Fin h) R) :
    adConj q l = (q : Matrix (Fin h) (Fin h) R) * l * (↑(q⁻¹) : Matrix (Fin h) (Fin h) R) :=
  rfl

/-- `Ad_q ∘ Ad_{q⁻¹} = id`. -/
theorem adConj_adConj_inv (q : (Matrix (Fin h) (Fin h) R)ˣ) (l : Matrix (Fin h) (Fin h) R) :
    adConj q (adConj q⁻¹ l) = l := by
  simp only [adConj_apply, inv_inv, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- The adjoint of `Ad_q` for the trace pairing is `Ad_{q⁻¹}`. -/
theorem trace_adConj_mul (q : (Matrix (Fin h) (Fin h) R)ˣ) (l m : Matrix (Fin h) (Fin h) R) :
    (adConj q l * m).trace = (l * adConj q⁻¹ m).trace := by
  simp only [adConj_apply, inv_inv, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The right logarithmic variation `δq q⁻¹` of a variation `δq` of an invertible block `q`. -/
def rlog (q : (Matrix (Fin h) (Fin h) R)ˣ) (δq : Matrix (Fin h) (Fin h) R) :
    Matrix (Fin h) (Fin h) R :=
  δq * (↑(q⁻¹) : Matrix (Fin h) (Fin h) R)

/-- A row of the infinitesimal diagonal action: `w ↦ w_c - Ad_q (w_p)` with `c ≠ p`. -/
structure DiagRow (κ : Type*) (R : Type*) [CommRing R] (h : ℕ) where
  /-- The index of the term without conjugation. -/
  c : κ
  /-- The index of the conjugated term. -/
  p : κ
  /-- The parameter. -/
  q : (Matrix (Fin h) (Fin h) R)ˣ
  /-- The two indices are distinct. -/
  ne : c ≠ p

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The infinitesimal diagonal action `Γ`: `(Γ w)_i = w_{c_i} - Ad_{q_i}(w_{p_i})`. -/
def diagAct (rows : ι → DiagRow κ R h) (w : κ → Matrix (Fin h) (Fin h) R) :
    ι → Matrix (Fin h) (Fin h) R :=
  fun i => w (rows i).c - adConj (rows i).q (w (rows i).p)

/-- The adjoint `Γ*`: `(Γ* f)_k = ∑_{c_i = k} f_i - ∑_{p_i = k} Ad_{q_i⁻¹}(f_i)`. -/
def diagActAdj (rows : ι → DiagRow κ R h) (f : ι → Matrix (Fin h) (Fin h) R) :
    κ → Matrix (Fin h) (Fin h) R :=
  fun k => ∑ i, ((if (rows i).c = k then f i else 0) -
    if (rows i).p = k then adConj (rows i).q⁻¹ (f i) else 0)

omit [DecidableEq ι] in
/-- `Γ*` is the adjoint of `Γ`: `⟨Γ w, f⟩ = ⟨w, Γ* f⟩`. -/
theorem lpair_diagAct (rows : ι → DiagRow κ R h) (w : κ → Matrix (Fin h) (Fin h) R)
    (f : ι → Matrix (Fin h) (Fin h) R) :
    lpair (diagAct rows w) f = lpair w (diagActAdj rows f) := by
  simp only [lpair, diagAct, diagActAdj, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_sub,
    Matrix.trace_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun k i => (w k * if (rows i).c = k then f i else 0).trace),
    Finset.sum_comm (f := fun k i =>
      (w k * if (rows i).p = k then adConj (rows i).q⁻¹ (f i) else 0).trace),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.sub_mul, Matrix.trace_sub, trace_adConj_mul]
  congr 1
  · rw [Finset.sum_eq_single (rows i).c (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    simp
  · rw [Finset.sum_eq_single (rows i).p (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    simp

/-- The block `Γ_i Γ_j*` of `Γ Γ*`, as a map on blocks. -/
def diagBlock (rows : ι → DiagRow κ R h) (i j : ι) (m : Matrix (Fin h) (Fin h) R) :
    Matrix (Fin h) (Fin h) R :=
  diagAct rows (diagActAdj rows (Pi.single j m)) i

omit [Fintype κ] in
/-- `Γ_i Γ_i* = 2 I`. -/
theorem diagBlock_self (rows : ι → DiagRow κ R h) (i : ι) (m : Matrix (Fin h) (Fin h) R) :
    diagBlock rows i i m = m + m := by
  have hne := (rows i).ne
  have key : ∀ k, diagActAdj rows (Pi.single i m) k =
      (if (rows i).c = k then m else 0) - if (rows i).p = k then adConj (rows i).q⁻¹ m else 0 := by
    intro k
    rw [diagActAdj, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [diagBlock, diagAct, key, key]
  simp [hne, Ne.symm hne, adConj_adConj_inv]

omit [Fintype κ] in
/-- `Γ*` of a list supported at one position. -/
theorem diagActAdj_single (rows : ι → DiagRow κ R h) (j : ι) (m : Matrix (Fin h) (Fin h) R)
    (k : κ) : diagActAdj rows (Pi.single j m) k =
      (if (rows j).c = k then m else 0) - if (rows j).p = k then adConj (rows j).q⁻¹ m else 0 := by
  rw [diagActAdj, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

omit [Fintype κ] in
/-- `(Γ Γ* f)_i = ∑_j Γ_i Γ_j* f_j`. -/
theorem diagAct_diagActAdj (rows : ι → DiagRow κ R h) (f : ι → Matrix (Fin h) (Fin h) R)
    (i : ι) : diagAct rows (diagActAdj rows f) i = ∑ j, diagBlock rows i j (f j) := by
  simp only [diagBlock, diagAct, diagActAdj_single]
  rw [Finset.sum_sub_distrib, ← map_sum]
  rfl

omit [DecidableEq ι] in
/-- The pairing of lists is symmetric. -/
theorem lpair_comm (f g : ι → Matrix (Fin h) (Fin h) R) : lpair f g = lpair g f :=
  Finset.sum_congr rfl fun _ _ => Matrix.trace_mul_comm _ _

omit [Fintype ι] in
/-- Pairing with a list supported at one position. -/
theorem lpair_single [Fintype ι] (f : ι → Matrix (Fin h) (Fin h) R) (i : ι)
    (m : Matrix (Fin h) (Fin h) R) : lpair f (Pi.single i m) = (f i * m).trace := by
  rw [lpair, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- The adjoint of the block `Γ_i Γ_j*` is `Γ_j Γ_i*`. -/
theorem trace_diagBlock_mul (rows : ι → DiagRow κ R h) (i j : ι)
    (m m' : Matrix (Fin h) (Fin h) R) :
    (diagBlock rows i j m * m').trace = (m * diagBlock rows j i m').trace := by
  rw [diagBlock, ← lpair_single, lpair_diagAct, lpair_comm, ← lpair_diagAct, lpair_single,
    Matrix.trace_mul_comm]
  rfl

variable [LinearOrder ι]

/-- The form `𝒦`: upper unitriangular in the order of `ι`, with `(i, j)` block
`Γ_i Γ_j*` for `i < j`. -/
def kForm (rows : ι → DiagRow κ R h) (f : ι → Matrix (Fin h) (Fin h) R) :
    ι → Matrix (Fin h) (Fin h) R :=
  fun i => f i + ∑ j, if i < j then diagBlock rows i j (f j) else 0

/-- The adjoint `𝒦*`: lower unitriangular, with `(j, i)` block `Γ_j Γ_i*` for `i < j`. -/
def kFormAdj (rows : ι → DiagRow κ R h) (f : ι → Matrix (Fin h) (Fin h) R) :
    ι → Matrix (Fin h) (Fin h) R :=
  fun j => f j + ∑ i, if i < j then diagBlock rows j i (f i) else 0

/-- `𝒦*` is the adjoint of `𝒦`: `⟨𝒦 f, g⟩ = ⟨f, 𝒦* g⟩`. -/
theorem lpair_kForm (rows : ι → DiagRow κ R h) (f g : ι → Matrix (Fin h) (Fin h) R) :
    lpair (kForm rows f) g = lpair f (kFormAdj rows g) := by
  simp only [lpair, kForm, kFormAdj, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · exact trace_diagBlock_mul rows i j (f j) (g i)
  · simp

omit [Fintype κ] in
/-- `𝒦 + 𝒦* = Γ Γ*`, since `Γ_i Γ_i* = 2 I`. -/
theorem kForm_add_kFormAdj (rows : ι → DiagRow κ R h) (f : ι → Matrix (Fin h) (Fin h) R) :
    kForm rows f + kFormAdj rows f = diagAct rows (diagActAdj rows f) := by
  funext i
  rw [diagAct_diagActAdj]
  have split : ∀ j, diagBlock rows i j (f j) =
      ((if i < j then diagBlock rows i j (f j) else 0) +
        if j < i then diagBlock rows i j (f j) else 0) + if i = j then f j + f j else 0 := by
    intro j
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij, not_lt.mpr hij.le, hij.ne]
    · simp [diagBlock_self]
    · simp [hij, not_lt.mpr hij.le, hij.ne']
  rw [Finset.sum_congr rfl fun j _ => split j, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq]
  simp only [Pi.add_apply, kForm, kFormAdj, Finset.mem_univ, ite_true]
  abel

end Counting
