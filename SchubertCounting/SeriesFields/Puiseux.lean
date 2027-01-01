module

public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.HahnSeries.PowerSeries
public import Mathlib.FieldTheory.IntermediateField.Basic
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
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.MvPowerSeries.LexOrder
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.MoveAdd
public import Mathlib.Tactic.TypeStar

/-!
# The Puiseux field over a field

For a field `k`, the Puiseux field `⋃_{a ≥ 1} k((t^{1/a}))` is realized inside the Hahn series
`HahnSeries ℚ k`: it is the union of the images of the Laurent series under the ramification
maps `t ↦ t^{1/a}`, that is, the series whose exponents have a common denominator. This is one
step of the construction of the field `𝔽` of iterated Puiseux series.

We also record the ramified power series maps `k⟦t⟧ → k((t^{1/a}))`, and show that finitely many
Puiseux series without negative exponents come from power series under one of them.
-/

@[expose] public section

namespace SeriesFields

open HahnSeries

section Embed

variable {Γ Γ' R : Type*} [PartialOrder Γ] [PartialOrder Γ'] [Zero R]

/-- A Hahn series lies in the image of the extension of the domain along an order embedding
exactly when its support lies in the range of the embedding. -/
theorem mem_range_embDomain_iff (f : Γ ↪o Γ') (x : HahnSeries Γ' R) :
    x ∈ Set.range (embDomain (R := R) f) ↔ x.support ⊆ Set.range f := by
  constructor
  · rintro ⟨y, rfl⟩
    exact support_embDomain_subset.trans (Set.image_subset_range _ _)
  · intro h
    refine ⟨⟨fun g => x.coeff (f g), ?_⟩, ?_⟩
    · rw [Set.isPWO_iff_exists_monotone_subseq]
      intro s hs
      obtain ⟨g, hg⟩ := Set.isPWO_iff_exists_monotone_subseq.1 x.isPWO_support (f ∘ s) hs
      exact ⟨g, fun m n hmn => f.le_iff_le.1 (hg hmn)⟩
    · ext c
      by_cases hc : c ∈ Set.range f
      · obtain ⟨g, rfl⟩ := hc
        rw [embDomain_coeff]
      · rw [embDomain_of_notMem_range hc]
        by_contra hne
        exact hc (h ((mem_support _ _).2 (Ne.symm hne)))

end Embed

variable (k : Type*) [Field k]

/-- The exponent map `n ↦ n / a` of the ramification `t ↦ t^{1/a}`. -/
def ramExp (a : ℕ+) : ℤ →+ ℚ :=
  (AddMonoidHom.mulLeft ((a : ℚ)⁻¹)).comp (Int.castAddHom ℚ)

/-- The ramification of exponents sends `n` to `n / a`. -/
theorem ramExp_apply (a : ℕ+) (n : ℤ) : ramExp a n = (n : ℚ) / a := by
  simp [ramExp, div_eq_inv_mul]

/-- The ramification of exponents preserves the order. -/
theorem ramExp_le_iff (a : ℕ+) (m n : ℤ) : ramExp a m ≤ ramExp a n ↔ m ≤ n := by
  rw [ramExp_apply, ramExp_apply, div_le_div_iff_of_pos_right (by positivity)]
  exact Int.cast_le

/-- The ramification of exponents is injective. -/
theorem ramExp_injective (a : ℕ+) : Function.Injective (ramExp a) := fun m n h =>
  le_antisymm ((ramExp_le_iff a m n).1 h.le) ((ramExp_le_iff a n m).1 h.ge)

/-- The ramification `k((t)) → k((t^{1/a}))`, `t ↦ t^{1/a}`. -/
noncomputable def ramHom (a : ℕ+) : HahnSeries ℤ k →+* HahnSeries ℚ k :=
  embDomainRingHom (ramExp a) (ramExp_injective a) (ramExp_le_iff a)

/-- A Hahn series lies in `k((t^{1/a}))` iff its exponents lie in `(1/a)ℤ`. -/
theorem mem_range_ramHom_iff (a : ℕ+) (x : HahnSeries ℚ k) :
    x ∈ (ramHom k a).range ↔ ∀ q ∈ x.support, ∃ n : ℤ, q = n / a := by
  rw [RingHom.mem_range]
  have := mem_range_embDomain_iff (R := k)
    ⟨⟨ramExp a, ramExp_injective a⟩, ramExp_le_iff a _ _⟩ x
  simp only [Set.mem_range] at this
  refine this.trans ⟨fun h q hq => ?_, fun h q hq => ?_⟩
  · obtain ⟨n, hn⟩ := h hq
    exact ⟨n, by rw [← hn]; exact ramExp_apply a n⟩
  · obtain ⟨n, hn⟩ := h q hq
    exact ⟨n, by rw [hn]; exact ramExp_apply a n⟩

/-- The Puiseux series as a subfield: the union of the images of the ramifications. -/
noncomputable def puiseuxSubfield : Subfield (HahnSeries ℚ k) :=
  ⨆ a : ℕ+, (ramHom k a).fieldRange

private theorem fieldRange_ramHom_mono (a b : ℕ+) :
    (ramHom k a).fieldRange ≤ (ramHom k (a * b)).fieldRange := by
  intro x hx
  rw [RingHom.mem_fieldRange, ← RingHom.mem_range, mem_range_ramHom_iff] at hx ⊢
  intro q hq
  obtain ⟨n, rfl⟩ := hx q hq
  refine ⟨n * b, ?_⟩
  push_cast
  rw [mul_div_mul_right _ _ (by positivity)]

/-- A Hahn series is a Puiseux series iff it lies in some `k((t^{1/a}))`. -/
theorem mem_puiseuxSubfield_iff (x : HahnSeries ℚ k) :
    x ∈ puiseuxSubfield k ↔ ∃ a : ℕ+, ∀ q ∈ x.support, ∃ n : ℤ, q = n / a := by
  rw [puiseuxSubfield, Subfield.mem_iSup_of_directed]
  · simp only [RingHom.mem_fieldRange, ← RingHom.mem_range, mem_range_ramHom_iff]
  · intro a b
    exact ⟨a * b, fieldRange_ramHom_mono k a b,
      (mul_comm a b) ▸ fieldRange_ramHom_mono k b a⟩

/-- Monomials `c t^q` are Puiseux series. -/
theorem single_mem_puiseuxSubfield (q : ℚ) (c : k) : single q c ∈ puiseuxSubfield k := by
  rw [mem_puiseuxSubfield_iff]
  refine ⟨⟨q.den, q.den_pos⟩, fun r hr => ⟨q.num, ?_⟩⟩
  have : r = q := by
    by_contra h
    exact (mem_support _ _).1 hr (by simp [h])
  subst this
  simp [Rat.num_div_den]

/-- **The Puiseux field** `⋃_{a ≥ 1} k((t^{1/a}))`, as a `k`-subfield of `HahnSeries ℚ k`. -/
noncomputable def puiseux : IntermediateField k (HahnSeries ℚ k) :=
  (puiseuxSubfield k).toIntermediateField fun c => by
    have e : algebraMap k (HahnSeries ℚ k) c = single 0 c := by
      rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, HahnSeries.ofPowerSeries_C]; rfl
    rw [e]
    exact single_mem_puiseuxSubfield k 0 c

/-- A Hahn series is a Puiseux series iff its exponents have a common denominator. -/
theorem mem_puiseux_iff (x : HahnSeries ℚ k) :
    x ∈ puiseux k ↔ ∃ a : ℕ+, ∀ q ∈ x.support, ∃ n : ℤ, q = n / a :=
  mem_puiseuxSubfield_iff k x

/-- Monomials `c t^q` are Puiseux series. -/
theorem single_mem_puiseux (q : ℚ) (c : k) : single q c ∈ puiseux k :=
  single_mem_puiseuxSubfield k q c

/-- A Hahn series whose support lies in the support of a Puiseux series is a Puiseux series. -/
theorem mem_puiseux_of_support_subset {x y : HahnSeries ℚ k} (hy : y ∈ puiseux k)
    (h : x.support ⊆ y.support) : x ∈ puiseux k := by
  rw [mem_puiseux_iff] at hy ⊢
  obtain ⟨a, ha⟩ := hy
  exact ⟨a, fun q hq => ha q (h hq)⟩

/-- The constants of the Puiseux field are the series concentrated in exponent `0`. -/
theorem algebraMap_puiseux_eq (c : k) :
    ((algebraMap k (puiseux k) c : puiseux k) : HahnSeries ℚ k) = single 0 c := by
  change algebraMap k (HahnSeries ℚ k) c = single 0 c
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]; rfl

end SeriesFields
