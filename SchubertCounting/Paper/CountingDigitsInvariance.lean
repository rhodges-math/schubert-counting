module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Int.LeastGreatest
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
public import Lean.Meta.Tactic.Simp.Rewrite
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Transform
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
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
# Invariance of a smallest maximizing subspace

Let `C_i : E → E'` be linear maps between finite-dimensional spaces over a division ring `K` (for
the digit computation, right spaces over `𝔻`, i.e. modules over `𝔻ᵐᵒᵖ`). For a subspace `X ⊆ E` put
`C(X) = ∑_i C_i X` (`imgSumL`) and `d(X) = dim X - dim C(X)` (`defectL`).

* `defectL_sup_inf`: `d(X₁ + X₂) + d(X₁ ∩ X₂) ≥ d(X₁) + d(X₂)`;
* `exists_isSmallestMax`: there is a smallest subspace maximizing `d`; `inf_isMax`: the
  intersection of two maximizers is a maximizer;
* **Invariance** (`IsSmallestMax.map_le`): if endomorphisms `a` of `E` and `b` of `E'`
  satisfy `C_i a = b C_i` for all `i`, the smallest maximizer `X` satisfies `aX ⊆ X`.
-/

@[expose] public section

namespace Counting

open Module

section Defect

variable {K : Type*} [DivisionRing K] {E E' : Type*} [AddCommGroup E] [Module K E]
  [AddCommGroup E'] [Module K E'] {ι : Type*}

/-- **`C(X) = ∑_i C_i X`.** -/
def imgSumL (C : ι → E →ₗ[K] E') (X : Submodule K E) : Submodule K E' := ⨆ i, X.map (C i)

/-- **`d(X) = dim X - dim C(X)`.** -/
noncomputable def defectL (C : ι → E →ₗ[K] E') (X : Submodule K E) : ℤ :=
  (finrank K X : ℤ) - finrank K (imgSumL C X)

/-- `X ↦ C(X)` is monotone. -/
theorem imgSumL_mono (C : ι → E →ₗ[K] E') {X X' : Submodule K E} (h : X ≤ X') :
    imgSumL C X ≤ imgSumL C X' :=
  iSup_mono fun _ => Submodule.map_mono h

/-- `C_i X ⊆ C(X)`. -/
theorem apply_mem_imgSumL (C : ι → E →ₗ[K] E') {X : Submodule K E} (i : ι) {x : E}
    (hx : x ∈ X) : C i x ∈ imgSumL C X :=
  (le_iSup (fun i => X.map (C i)) i) ⟨x, hx, rfl⟩

/-- `C` preserves sums: `C(X₁ + X₂) = C(X₁) + C(X₂)`. -/
theorem imgSumL_sup (C : ι → E →ₗ[K] E') (X₁ X₂ : Submodule K E) :
    imgSumL C (X₁ ⊔ X₂) = imgSumL C X₁ ⊔ imgSumL C X₂ := by
  simp only [imgSumL, Submodule.map_sup, iSup_sup_eq]

/-- `C(X₁ ∩ X₂) ⊆ C(X₁) ∩ C(X₂)`. -/
theorem imgSumL_inf_le (C : ι → E →ₗ[K] E') (X₁ X₂ : Submodule K E) :
    imgSumL C (X₁ ⊓ X₂) ≤ imgSumL C X₁ ⊓ imgSumL C X₂ :=
  le_inf (imgSumL_mono C inf_le_left) (imgSumL_mono C inf_le_right)

/-- If `C_i a = b C_i` for all `i`, then `C(aX) = b C(X)`. -/
theorem imgSumL_map (C : ι → E →ₗ[K] E') (a : E →ₗ[K] E) (b : E' →ₗ[K] E')
    (hab : ∀ i, (C i).comp a = b.comp (C i)) (X : Submodule K E) :
    imgSumL C (X.map a) = (imgSumL C X).map b := by
  simp only [imgSumL, Submodule.map_iSup, ← Submodule.map_comp, hab]

variable [FiniteDimensional K E] [FiniteDimensional K E']

/-- **`d(X₁ + X₂) + d(X₁ ∩ X₂) ≥ d(X₁) + d(X₂)`.** -/
theorem defectL_sup_inf (C : ι → E →ₗ[K] E') (X₁ X₂ : Submodule K E) :
    defectL C X₁ + defectL C X₂ ≤ defectL C (X₁ ⊔ X₂) + defectL C (X₁ ⊓ X₂) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq X₁ X₂
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (imgSumL C X₁) (imgSumL C X₂)
  have h3 := Submodule.finrank_mono (imgSumL_inf_le C X₁ X₂)
  have h4 : finrank K ↥(imgSumL C (X₁ ⊔ X₂)) = finrank K ↥(imgSumL C X₁ ⊔ imgSumL C X₂) := by
    rw [imgSumL_sup]
  simp only [defectL]
  omega

omit [FiniteDimensional K E'] in
/-- `dim aX + dim (X ∩ ker a) = dim X`. -/
theorem finrank_map_add_inf_ker (a : E →ₗ[K] E') (X : Submodule K E) :
    finrank K (X.map a) + finrank K ↥(X ⊓ LinearMap.ker a) = finrank K X := by
  have h := LinearMap.finrank_range_add_finrank_ker (a.domRestrict X)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have e : (LinearMap.ker a).comap X.subtype = (X ⊓ LinearMap.ker a).comap X.subtype := by
    ext x; simp
  rw [e, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at h
  exact h

omit [FiniteDimensional K E'] in
/-- `d(X) ≤ dim E`. -/
theorem defectL_le (C : ι → E →ₗ[K] E') (X : Submodule K E) :
    defectL C X ≤ finrank K E := by
  have := Submodule.finrank_le X
  simp only [defectL]
  omega

/-- `X` maximizes `d`. -/
def IsMaxDefect (C : ι → E →ₗ[K] E') (X : Submodule K E) : Prop :=
  ∀ X' : Submodule K E, defectL C X' ≤ defectL C X

/-- `X` is the **smallest maximizer** of `d`: it maximizes `d` and is contained in every
maximizer. -/
def IsSmallestMax (C : ι → E →ₗ[K] E') (X : Submodule K E) : Prop :=
  IsMaxDefect C X ∧ ∀ X', defectL C X' = defectL C X → X ≤ X'

omit [FiniteDimensional K E'] in
/-- `d` attains a maximum. -/
theorem exists_isMaxDefect (C : ι → E →ₗ[K] E') : ∃ X, IsMaxDefect C X := by
  obtain ⟨m, ⟨X, rfl⟩, hm⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ X : Submodule K E, defectL C X = z)
    ⟨finrank K E, fun _ ⟨X, hX⟩ => hX ▸ defectL_le C X⟩ ⟨_, ⊥, rfl⟩
  exact ⟨X, fun X' => hm _ ⟨X', rfl⟩⟩

/-- The intersection of two maximizers is a maximizer. -/
theorem inf_isMax (C : ι → E →ₗ[K] E') {X₁ X₂ : Submodule K E} (h₁ : IsMaxDefect C X₁)
    (h₂ : IsMaxDefect C X₂) : IsMaxDefect C (X₁ ⊓ X₂) := by
  intro X'
  have := defectL_sup_inf C X₁ X₂
  have := h₁ (X₁ ⊔ X₂)
  have := h₂ X'
  have := h₁ X₂
  have := h₂ X₁
  omega

/-- **A smallest maximizer exists.** A maximizer of least dimension is contained in every
maximizer, since the intersection with any maximizer is again a maximizer. -/
theorem exists_isSmallestMax (C : ι → E →ₗ[K] E') : ∃ X, IsSmallestMax C X := by
  classical
  obtain ⟨X₀, h₀⟩ := exists_isMaxDefect C
  have hP : ∃ n, ∃ X : Submodule K E, IsMaxDefect C X ∧ finrank K X = n := ⟨_, X₀, h₀, rfl⟩
  obtain ⟨X, hX, hXn⟩ := Nat.find_spec hP
  refine ⟨X, hX, fun X' hX' => ?_⟩
  have hX'm : IsMaxDefect C X' := fun Z => hX' ▸ hX Z
  have hZ := inf_isMax C hX hX'm
  have hle : Nat.find hP ≤ finrank K ↥(X ⊓ X') := Nat.find_min' hP ⟨_, hZ, rfl⟩
  have heq : X ⊓ X' = X := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  exact heq ▸ inf_le_right

end Defect

section Endo

variable {K : Type*} [DivisionRing K] {E : Type*} [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]

omit [FiniteDimensional K E] in
/-- `a(X ∩ a⁻¹X) = X ∩ aX`. -/
theorem map_inf_comap (a : E →ₗ[K] E) (X : Submodule K E) :
    (X ⊓ X.comap a).map a = X ⊓ X.map a := by
  ext y
  simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap]
  constructor
  · rintro ⟨x, ⟨hx, hax⟩, rfl⟩
    exact ⟨hax, x, hx, rfl⟩
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨x, ⟨hx, hy⟩, rfl⟩

/-- **`dim (X ∩ a⁻¹X) + dim (X + aX) = 2 dim X`**: the map `X → (X + aX)/X` induced by `a` is
onto with kernel `X ∩ a⁻¹X`. -/
theorem finrank_inf_comap_add_sup_map (a : E →ₗ[K] E) (X : Submodule K E) :
    (finrank K ↥(X ⊓ X.comap a) : ℤ) + finrank K ↥(X ⊔ X.map a) = 2 * finrank K X := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq X (X.map a)
  have h2 := finrank_map_add_inf_ker a X
  have h3 := finrank_map_add_inf_ker a (X ⊓ X.comap a)
  rw [map_inf_comap] at h3
  have e : X ⊓ X.comap a ⊓ LinearMap.ker a = X ⊓ LinearMap.ker a := by
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_comap, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨hx, -⟩, h⟩; exact ⟨hx, h⟩
    · rintro ⟨hx, h⟩; exact ⟨⟨hx, by rw [h]; exact X.zero_mem⟩, h⟩
  rw [e] at h3
  omega

end Endo

section Intertwining

variable {K : Type*} [DivisionRing K] {E E' : Type*} [AddCommGroup E] [Module K E]
  [AddCommGroup E'] [Module K E'] [FiniteDimensional K E] [FiniteDimensional K E'] {ι : Type*}

/-- **Invariance of the smallest maximizer.** If endomorphisms `a` of `E` and `b` of `E'` satisfy
`C_i a = b C_i` for all `i`, then the smallest maximizer `X` of `d` satisfies `aX ⊆ X`. -/
theorem IsSmallestMax.map_le {C : ι → E →ₗ[K] E'} {X : Submodule K E}
    (hX : IsSmallestMax C X) (a : E →ₗ[K] E) (b : E' →ₗ[K] E')
    (hab : ∀ i, (C i).comp a = b.comp (C i)) : X.map a ≤ X := by
  have hsup : imgSumL C (X ⊔ X.map a) = (imgSumL C X) ⊔ (imgSumL C X).map b := by
    rw [imgSumL_sup, imgSumL_map C a b hab]
  have hinf : imgSumL C (X ⊓ X.comap a) ≤ (imgSumL C X) ⊓ (imgSumL C X).comap b := by
    refine le_inf (imgSumL_mono C inf_le_left) (iSup_le fun i => ?_)
    rintro _ ⟨x, ⟨-, hax⟩, rfl⟩
    show b (C i x) ∈ (imgSumL C X)
    rw [← LinearMap.comp_apply, ← hab, LinearMap.comp_apply]
    exact apply_mem_imgSumL C i hax
  have e1 := finrank_inf_comap_add_sup_map a X
  have e2 := finrank_inf_comap_add_sup_map b (imgSumL C X)
  have e3 := Submodule.finrank_mono hinf
  have hmax := hX.1 (X ⊔ X.map a)
  have hmax' := hX.1 (X ⊓ X.comap a)
  have e4 : finrank K ↥(imgSumL C (X ⊔ X.map a)) =
      finrank K ↥((imgSumL C X) ⊔ (imgSumL C X).map b) := by
    rw [hsup]
  have hd : defectL C (X ⊓ X.comap a) = defectL C X := by
    simp only [defectL] at hmax hmax' ⊢
    omega
  have hle : X ≤ (X ⊓ X.comap a) := hX.2 (X ⊓ X.comap a) hd
  rintro _ ⟨x, hx, rfl⟩
  exact (hle hx).2

end Intertwining

end Counting
