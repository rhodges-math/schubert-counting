module

public import Mathlib.LinearAlgebra.Countable
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic.Linarith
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
public import Lean.Meta.Tactic.Simp.Rewrite
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Transform
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Card
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.CountableCover
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.Topology.Metrizable.Real
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.WithTopology

/-!
# Rigidity under variation of one cost

An affine branch with rational slopes and intercepts in a fixed rational subspace
preserves independence at every cost outside that subspace. A span constraint then
forces the branch through a prescribed independent family to be constant. Closed
interval branches propagate this conclusion throughout the cost interval.
-/

@[expose] public section

namespace Counting

open Set

/-- A closed interval piece of a real value family, with rational slopes. -/
structure GaussValuePiece (ι : Type*) where
  /-- The costs at which the piece applies. -/
  domain : Set ℝ
  /-- The piece contains its endpoints. -/
  closed : IsClosed domain
  /-- The piece contains all costs between any two of its members. -/
  interval : OrdConnected domain
  /-- The change in each value per unit cost. -/
  slope : ι → ℚ
  /-- The value at cost zero of the extended affine function. -/
  intercept : ι → ℝ

namespace GaussValuePiece

variable {ι : Type*} (p : GaussValuePiece ι)

/-- The affine value family on a piece. -/
noncomputable def eval (h : ℝ) (i : ι) : ℝ := p.slope i • h + p.intercept i

private theorem continuous_eval : Continuous p.eval := by
  refine continuous_pi fun i => ?_
  simp only [eval, Rat.smul_def]
  exact (continuous_id.const_mul (p.slope i : ℝ)).add_const (p.intercept i)

private theorem sum_smul_eval [Fintype ι] (c : ι → ℚ) (h : ℝ) :
    ∑ i, c i • p.eval h i =
      (∑ i, c i * p.slope i) • h + ∑ i, c i • p.intercept i := by
  simp only [eval, smul_add, Finset.sum_add_distrib, smul_smul, Finset.sum_smul]

private theorem independent_eval [Fintype ι]
    {L : Submodule ℚ ℝ} (hb : ∀ i, p.intercept i ∈ L) {x h : ℝ}
    (hx : LinearIndependent ℚ (p.eval x)) (hh : h ∉ L) :
    LinearIndependent ℚ (p.eval h) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rw [p.sum_smul_eval] at hc
  have hb' : (∑ i, c i • p.intercept i) ∈ L :=
    L.sum_mem fun i _ => L.smul_mem (c i) (hb i)
  have hmem : (∑ i, c i * p.slope i) • h ∈ L := by
    have hEq := eq_neg_of_add_eq_zero_left hc
    rw [hEq]
    exact L.neg_mem hb'
  have hs : ∑ i, c i * p.slope i = 0 := by
    by_contra hne
    exact hh ((L.smul_mem_iff hne).mp hmem)
  exact Fintype.linearIndependent_iff.mp hx c (by
    rw [p.sum_smul_eval, hs, zero_smul, zero_add]
    simpa [hs] using hc)

private theorem exists_cost_ne {s U : Set ℝ} (hs : OrdConnected s) (hU : IsOpen U)
    {L : Submodule ℚ ℝ} (hd : Dense (L : Set ℝ)ᶜ) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) (hxu : x ∈ U) (hyx : y ≠ x) :
    ∃ h ∈ s, h ∈ U ∧ h ∉ L ∧ h ≠ x := by
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp hU x hxu
  rcases lt_or_gt_of_ne hyx with hlt | hgt
  · have hw : max y (x - ε) < x := max_lt hlt (by linarith)
    obtain ⟨h, hh, hm⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hw)
    refine ⟨h, hs.out hy hx ⟨(le_max_left _ _).trans hm.1.le, hm.2.le⟩, ?_, hh,
      hm.2.ne⟩
    apply hb
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [(le_max_right y (x - ε)).trans_lt hm.1],
      by linarith [hm.2]⟩
  · have hw : x < min y (x + ε) := lt_min hgt (by linarith)
    obtain ⟨h, hh, hm⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hw)
    refine ⟨h, hs.out hx hy ⟨hm.1.le, hm.2.le.trans (min_le_left _ _)⟩, ?_, hh,
      hm.1.ne'⟩
    apply hb
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hm.1],
      by linarith [hm.2.trans_le (min_le_right y (x + ε))]⟩

/-- On an interval piece, one independent value in the open admissible set fixes the
entire piece when all nearby independent families span the fixed rational subspace. -/
theorem eqOn_of_hit [Fintype ι] {L : Submodule ℚ ℝ} [FiniteDimensional ℚ L]
    (hcard : Module.finrank ℚ L = Fintype.card ι) (hb : ∀ i, p.intercept i ∈ L)
    {U : Set (ι → ℝ)} (hU : IsOpen U) {x : ℝ} (hx : x ∈ p.domain)
    (hxU : p.eval x ∈ U) (hxind : LinearIndependent ℚ (p.eval x))
    (hspan : ∀ h ∈ p.domain, h ∉ L → p.eval h ∈ U →
      LinearIndependent ℚ (p.eval h) → L ≤ Submodule.span ℚ (range (p.eval h))) :
    EqOn p.eval (fun _ => p.eval x) p.domain := by
  classical
  intro y hy
  by_cases hyx : y = x
  · simp [hyx]
  have hOpen : IsOpen (p.eval ⁻¹' U) := hU.preimage p.continuous_eval
  have hCount : Countable L := Countable.of_moduleFinite (R := ℚ)
  have hDense : Dense (L : Set ℝ)ᶜ := (countable_coe_iff.mp hCount).dense_compl ℝ
  obtain ⟨h, hh, hhU, hn, _⟩ := exists_cost_ne p.interval hOpen hDense hx hy hxU hyx
  have hi := p.independent_eval hb hxind hn
  let V := Submodule.span ℚ (range (p.eval h))
  let : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (finite_range _)
  have heq : L = V := Submodule.eq_of_le_of_finrank_le (hspan h hh hn hhU hi) (by
    rw [show Module.finrank ℚ V = Fintype.card ι from finrank_span_eq_card hi, hcard])
  have hz (i : ι) : p.slope i = 0 := by
    have hv : p.eval h i ∈ L := heq.symm ▸ Submodule.subset_span (mem_range_self i)
    have hm : p.slope i • h ∈ L := by
      simpa [eval] using L.sub_mem hv (hb i)
    by_contra hne
    exact hn ((L.smul_mem_iff hne).mp hm)
  funext i
  simp [eval, hz]

end GaussValuePiece

/-- A value that is constant on every closed piece it meets is constant on a connected finite cover.
-/
theorem eqOn_of_finite_closed_cover {X Y τ : Type*} [TopologicalSpace X] [Finite τ]
    {I : Set X} (hI : IsPreconnected I) (S : τ → Set X) (hcover : I = ⋃ j, S j)
    (hclosed : ∀ j, IsClosed (S j)) (v : X → Y) {x : X} (hx : x ∈ I)
    {ω : Y} (hxω : v x = ω)
    (hit : ∀ {j h}, h ∈ S j → v h = ω → EqOn v (fun _ => ω) (S j)) :
    EqOn v (fun _ => ω) I := by
  classical
  let good (j : τ) : Prop := EqOn v (fun _ => ω) (S j)
  let A : Set X := ⋃ j, if good j then S j else ∅
  let B : Set X := ⋃ j, if good j then ∅ else S j
  have ha {h} (hh : h ∈ A) : v h = ω := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hh
    by_cases hgood : good j
    · exact hgood (by simpa [hgood] using hj)
    · simp [hgood] at hj
  have hbad {h} (hh : h ∈ B) : v h ≠ ω := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hh
    by_cases hgood : good j
    · simp [hgood] at hj
    · exact fun hv => hgood (hit (by simpa [hgood] using hj) hv)
  have hAc : IsClosed A := isClosed_iUnion_of_finite fun j => by
    by_cases h : good j <;> simp [h, hclosed j]
  have hBc : IsClosed B := isClosed_iUnion_of_finite fun j => by
    by_cases h : good j <;> simp [h, hclosed j]
  have huv : I ⊆ A ∪ B := by
    intro h hh
    rw [hcover] at hh
    obtain ⟨j, hj⟩ := mem_iUnion.mp hh
    by_cases hgood : good j
    · exact Or.inl (mem_iUnion.mpr ⟨j, by simpa [hgood] using hj⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨j, by simpa [hgood] using hj⟩)
  have hd : I ∩ (A ∩ B) = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h =>
    hbad h.2.2 (ha h.2.1)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hI A B hAc hBc huv hd with h | h
  · exact fun _ hh => ha (h hh)
  · exact False.elim (hbad (h hx) hxω)

/-- A continuous piecewise-affine value family is constant throughout its cost interval
once it reaches an independent admissible target with the prescribed span constraint. -/
theorem gauss_values_const {ι σ : Type*} [Fintype ι] [Finite σ] {L : Submodule ℚ ℝ}
    [FiniteDimensional ℚ L] (hcard : Module.finrank ℚ L = Fintype.card ι)
    {I : Set ℝ} (hI : IsPreconnected I) {U : Set (ι → ℝ)} (hU : IsOpen U)
    (v : ℝ → ι → ℝ) (p : σ → GaussValuePiece ι) (hcover : I = ⋃ j, (p j).domain)
    (hfit : ∀ j, EqOn v (p j).eval (p j).domain)
    (hb : ∀ j i, (p j).intercept i ∈ L) {x : ℝ} (hx : x ∈ I)
    {ω : ι → ℝ} (hxω : v x = ω) (hω : ω ∈ U) (hi : LinearIndependent ℚ ω)
    (hspan : ∀ h ∈ I, h ∉ L → v h ∈ U →
      LinearIndependent ℚ (v h) → L ≤ Submodule.span ℚ (range (v h))) :
    EqOn v (fun _ => ω) I := by
  classical
  let good (j : σ) : Prop := EqOn v (fun _ => ω) (p j).domain
  have hit {j h} (hh : h ∈ (p j).domain) (hv : v h = ω) : good j := by
    have he : (p j).eval h = ω := (hfit j hh).symm.trans hv
    have hc := (p j).eqOn_of_hit hcard (hb j) hU hh (he.symm ▸ hω) (he.symm ▸ hi)
      (fun y hy hyl hyU hyi => by
        have hyI : y ∈ I := hcover.symm ▸ mem_iUnion.mpr ⟨j, hy⟩
        rw [← hfit j hy] at hyU hyi ⊢
        exact hspan y hyI hyl hyU hyi)
    intro y hy
    exact (hfit j hy).trans ((hc hy).trans he)
  exact eqOn_of_finite_closed_cover hI (fun j => (p j).domain) hcover
    (fun j => (p j).closed) v hx hxω hit

end Counting
