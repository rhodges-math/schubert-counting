module

public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.RingTheory.OreLocalization.OreSet
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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
# Rational functions in a central variable over a division ring

For a division ring `D`, the polynomial ring `D[λ]` in a central variable satisfies the left Ore
condition: for `r` and `q ≠ 0` the left `D`-spaces `D[λ]_{<n+1} r` and `D[λ]_{<n+1} q`, of
dimension `n + 1` inside `D[λ]_{<2n+1}` (`n = deg r + deg q`), meet nontrivially (`poly_ore`).
Hence `D[λ]` has a division ring of fractions `D(λ)` (`CentralFrac D`), and an injective ring
homomorphism from `D[λ]` into a division ring extends to `D(λ)` (`fracLift`). This is the
division ring `𝔻(λ)` of the proof that the least pair is homogeneous.
-/

@[expose] public section

namespace Counting

open Polynomial nonZeroDivisors Module OreLocalization

variable {D : Type*} [DivisionRing D]

/-- Right multiplication by `q` on `D[λ]`, a left `D`-linear map. -/
noncomputable def polyMulRight (q : D[X]) : D[X] →ₗ[D] D[X] where
  toFun u := u * q
  map_add' u v := add_mul u v q
  map_smul' c u := by simp only [smul_eq_C_mul, mul_assoc, RingHom.id_apply]

private theorem mem_degreeLT_mul {N : ℕ} {u : D[X]} (hu : u ∈ degreeLT D N) (q : D[X]) :
    u * q ∈ degreeLT D (N + q.natDegree) := by
  rw [mem_degreeLT] at hu ⊢
  by_cases h0 : u * q = 0
  · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
  have hu0 : u ≠ 0 := fun h => h0 (by rw [h, zero_mul])
  have hN : u.natDegree < N := by
    rw [degree_eq_natDegree hu0] at hu; exact_mod_cast hu
  rw [degree_eq_natDegree h0]
  exact_mod_cast (natDegree_mul_le (p := u) (q := q)).trans_lt (by omega)

private theorem finrank_degreeLT (N : ℕ) : finrank D (degreeLT D N) = N := by
  rw [(degreeLTEquiv D N).finrank_eq, finrank_fin_fun]

private instance (N : ℕ) : Module.Finite D (degreeLT D N) :=
  Module.Finite.equiv (degreeLTEquiv D N).symm

/-- **The left Ore condition** for `D[λ]`: for `r` and `q ≠ 0` there are `u ≠ 0` and `v` with
`u r = v q`. -/
theorem poly_ore (r : D[X]) {q : D[X]} (hq : q ≠ 0) : ∃ u v : D[X], u ≠ 0 ∧ u * r = v * q := by
  by_cases hr : r = 0
  · exact ⟨1, 0, one_ne_zero, by rw [hr, mul_zero, zero_mul]⟩
  set n := r.natDegree + q.natDegree
  have hinj : ∀ {p : D[X]}, p ≠ 0 → Function.Injective (polyMulRight p) :=
    fun hp u v h => mul_right_cancel₀ hp h
  set A := (degreeLT D (n + 1)).map (polyMulRight r)
  set B := (degreeLT D (n + 1)).map (polyMulRight q)
  have hAd : finrank D A = n + 1 := by
    rw [← (Submodule.equivMapOfInjective _ (hinj hr) _).finrank_eq, finrank_degreeLT]
  have hBd : finrank D B = n + 1 := by
    rw [← (Submodule.equivMapOfInjective _ (hinj hq) _).finrank_eq, finrank_degreeLT]
  have hle : A ⊔ B ≤ degreeLT D (n + 1 + n) := by
    refine sup_le ?_ ?_ <;> rintro _ ⟨u, hu, rfl⟩
    · exact degreeLT_mono (by omega) (mem_degreeLT_mul hu r)
    · exact degreeLT_mono (by omega) (mem_degreeLT_mul hu q)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hsup := Submodule.finrank_mono hle
  rw [finrank_degreeLT] at hsup
  have hpos : 0 < finrank D (A ⊓ B : Submodule D D[X]) := by omega
  have hne : A ⊓ B ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨⟨u, -, hu⟩, ⟨v, -, hv⟩⟩ := hx
  refine ⟨u, v, fun h => hx0 ?_, ?_⟩
  · rw [← hu]; change u * r = 0; rw [h, zero_mul]
  · change u * r = x at hu; change v * q = x at hv; rw [hu, hv]

/-- `D[λ]` is a left Ore domain. -/
noncomputable instance polyOreSet : OreSet (D[X])⁰ :=
  Classical.choice <| OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr fun r s => by
    obtain ⟨u, v, hu, h⟩ := poly_ore r (nonZeroDivisors.coe_ne_zero s)
    exact ⟨v, ⟨u, mem_nonZeroDivisors_of_ne_zero hu⟩, h⟩

variable (D) in
/-- **`D(λ)`**: the division ring of fractions of `D[λ]`. -/
abbrev CentralFrac : Type _ := OreLocalization (D[X])⁰ D[X]

/-- The polynomial `p` as an element of `D(λ)`. -/
noncomputable def fracOf : D[X] →+* CentralFrac D := OreLocalization.numeratorRingHom

variable {T : Type*} [DivisionRing T]

/-- An injective ring homomorphism `D[λ] → T` into a division ring extends to `D(λ)`. -/
noncomputable def fracLift (f : D[X] →+* T) (hf : Function.Injective f) : CentralFrac D →+* T :=
  OreLocalization.universalHom f
    { toFun := fun s => Units.mk0 (f (s : D[X])) ((map_ne_zero_iff f hf).mpr
        (nonZeroDivisors.coe_ne_zero s))
      map_one' := Units.ext (map_one f)
      map_mul' := fun s t => Units.ext (map_mul f (s : D[X]) t) } fun _ => rfl

/-- `fracLift f` extends `f`. -/
theorem fracLift_fracOf (f : D[X] →+* T) (hf : Function.Injective f) (p : D[X]) :
    fracLift f hf (fracOf p) = f p :=
  OreLocalization.universalHom_commutes _ _ _

end Counting
