module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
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
public import Init.Data.Repr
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
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.SnakeLemma
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Algebra.Star.Pi
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.SModEq.Pow
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Ideal.IsPrincipal
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.WithTopology
public import TauCeti.Algebra.HopfAlgebra.TensorShear
public import TauCeti.Algebra.Module.LinearMap.EndQuotient
public import TauCeti.Algebra.Module.LocalizedModule.Basic
public import TauCeti.Algebra.Module.Projective.LinearMap
public import TauCeti.Algebra.Module.Submodule.Map
public import TauCeti.Data.Fin.SuccAbove
public import TauCeti.Data.Fin.Tuple.Basic
public import TauCeti.GroupTheory.Index.Exact
public import TauCeti.LinearAlgebra.Dual.Divisibility
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.LinearAlgebra.Isomorphisms
public import TauCeti.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.Submodule.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Tower
public import TauCeti.RingTheory.Flat.FractionRing
public import TauCeti.RingTheory.Flat.NonZeroDivisors
public import TauCeti.RingTheory.Flat.TensorProduct
public import TauCeti.RingTheory.Flat.TorsionFree
public import TauCeti.RingTheory.Ideal.Colon
public import TauCeti.RingTheory.Ideal.Extended
public import TauCeti.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Ideal.Span.Pair
public import TauCeti.RingTheory.Regular.IsSMulRegular
public import TauCeti.RingTheory.Regular.Pair
public import TauCeti.RingTheory.RingHom.Quotient
public import TauCeti.RingTheory.TensorProduct.IsIntegral
public import TauCeti.RingTheory.TensorProduct.Quotient
import all TauCeti.Algebra.AlgebraicGroup.Hopf.Map

/-!
# Torus Point Character Values

Ground-field points of a fixed closed split torus of an affine group, and
prescribed character values at such points.

The torus is given by a Hopf ideal `I` of the coordinate algebra `B` together
with a surjective bialgebra map `π : B → K[M]`, `M = ℤ^(ι)` written
multiplicatively, whose kernel is exactly `I`. Its `K`-points are the subgroup
`quotientPointsSubgroup … I (CommAlgCat.of K K)` of the convolution group of
`K`-points of `B`; the value of a point `t` of `K[M]` at a character `χ` is
`t.ofConv (MonoidAlgebra.single χ 1)`.

Over an algebraically closed field, values at `ℤ`-linearly independent
characters may be prescribed arbitrarily in `Kˣ`. The proof uses only that
`Kˣ` is a divisible abelian group, hence an injective `ℤ`-module (Baer). -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

open TauCeti WithConv

universe u

section Points

variable {K B ι : Type u} [Field K] [CommRing B] [HopfAlgebra K B]

local notation "M" => Multiplicative (ι →₀ ℤ)

/-- A `K`-point of the original group lies in the point subgroup cut out by the
torus ideal `I` exactly when it is the image `mapDomain π t` of a `K`-point `t`
of the split torus `K[M]`. The kernel of `π` is `I` and `π` is surjective. -/
theorem mem_torusPoints_iff
    (I : HopfIdeal K B)
    (π : B →ₐc[K] MonoidAlgebra K M) (hπ : Function.Surjective π)
    (hker : ∀ a : B, π a = 0 ↔ a ∈ I.toIdeal)
    (g : WithConv (B →ₐ[K] K)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of K B) I
        (CommAlgCat.of K K) ↔
      ∃ t : WithConv (MonoidAlgebra K M →ₐ[K] K), g = BialgHom.mapDomain π t := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  constructor
  · intro hg
    have hπker : RingHom.ker π.toAlgHom.toRingHom ≤ RingHom.ker g.ofConv.toRingHom := by
      intro b hb
      apply RingHom.mem_ker.mpr
      exact hg b ((hker b).mp (RingHom.mem_ker.mp hb))
    refine ⟨toConv (_root_.AlgHom.liftOfSurjective π.toAlgHom hπ g.ofConv hπker), ?_⟩
    apply WithConv.ofConv_injective
    exact (_root_.AlgHom.liftOfSurjective_comp π.toAlgHom hπ g.ofConv hπker).symm
  · rintro ⟨t, rfl⟩ a ha
    change t.ofConv (π a) = 0
    rw [(hker a).mpr ha, map_zero]

/-- Every point `mapDomain π t` lies in the torus point subgroup. -/
theorem mapDomain_mem_torusPoints
    (I : HopfIdeal K B)
    (π : B →ₐc[K] MonoidAlgebra K M) (hπ : Function.Surjective π)
    (hker : ∀ a : B, π a = 0 ↔ a ∈ I.toIdeal)
    (t : WithConv (MonoidAlgebra K M →ₐ[K] K)) :
    BialgHom.mapDomain π t ∈
      CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of K B) I (CommAlgCat.of K K) :=
  (mem_torusPoints_iff I π hπ hker _).mpr ⟨t, rfl⟩

end Points

section Characters

variable {K ι : Type u} [Field K]

local notation "M" => Multiplicative (ι →₀ ℤ)

/-- The value of a torus point at an inverse character is the inverse value. -/
theorem torusPoint_character_inv (t : WithConv (MonoidAlgebra K M →ₐ[K] K)) (α : M) :
    t.ofConv (MonoidAlgebra.single α⁻¹ 1) = (t.ofConv (MonoidAlgebra.single α 1))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul,
    ← MonoidAlgebra.one_def, map_one]

/-- In an algebraically closed field every unit has an `n`-th root for every
nonzero integer `n`. -/
private theorem units_zpow_surjective [IsAlgClosed K] {n : ℤ} (hn : n ≠ 0) :
    Function.Surjective (fun u : Kˣ => u ^ n) := by
  intro u
  have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : K) hpos
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hpos.ne'] at hz
    exact u.ne_zero hz.symm
  let v := Units.mk0 z hz0
  have hv : v ^ n.natAbs = u := Units.ext (by simp [v, hz])
  rcases Int.natAbs_eq n with h | h
  · refine ⟨v, ?_⟩
    change v ^ n = u
    rw [h, zpow_natCast, hv]
  · refine ⟨v⁻¹, ?_⟩
    change v⁻¹ ^ n = u
    rw [h, zpow_neg, zpow_natCast, inv_pow, inv_inv, hv]

/-- **Prescribed character values.** Over an algebraically closed field, for a
family of characters `χ s` of the split torus that is linearly independent over
`ℤ` in `ι →₀ ℤ`, and arbitrary units `c s`, there is a `K`-point `t` of the torus
with `t(χ s) = c s` for every `s`. -/
theorem exists_torusPoint_character_values [IsAlgClosed K]
    {S : Type*} (χ : S → M)
    (hχ : LinearIndependent ℤ (fun s => Multiplicative.toAdd (χ s)))
    (c : S → Kˣ) :
    ∃ t : WithConv (MonoidAlgebra K M →ₐ[K] K),
      ∀ s, t.ofConv (MonoidAlgebra.single (χ s) 1) = c s := by
  have _ : IsDivisibleBy (Additive Kˣ) ℕ :=
    (isDivisibleBy_iff_smul_surjective (Additive Kˣ) ℕ).mpr fun {n} hn a => by
      obtain ⟨v, hv⟩ := units_zpow_surjective (K := K) (Int.natCast_ne_zero.mpr hn)
        (Additive.toMul a)
      exact ⟨Additive.ofMul v, by
        change n • Additive.ofMul v = a
        rw [← natCast_zsmul]
        rw [← ofMul_zpow]
        exact congrArg Additive.ofMul hv⟩
  let v : S → (ι →₀ ℤ) := fun s => Multiplicative.toAdd (χ s)
  let N := Submodule.span ℤ (Set.range v)
  let b : Module.Basis S ℤ N := Module.Basis.span hχ
  let g : N →ₗ[ℤ] Additive Kˣ := b.constr ℤ (fun s => Additive.ofMul (c s))
  obtain ⟨h, hh⟩ := (Module.Baer.of_isDivisibleBy (Additive Kˣ)).extension_property
    N.subtype N.injective_subtype g
  let φ : M →* K :=
    { toFun := fun m => ((Additive.toMul (h (Multiplicative.toAdd m)) : Kˣ) : K)
      map_one' := by simp
      map_mul' := by intro a b; simp }
  refine ⟨toConv (MonoidAlgebra.lift K K M φ), fun s => ?_⟩
  change MonoidAlgebra.lift K K M φ (MonoidAlgebra.single (χ s) 1) = c s
  rw [MonoidAlgebra.lift_single, one_smul]
  have hs : h (v s) = Additive.ofMul (c s) := by
    have hc := LinearMap.congr_fun hh (b s)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, b, g,
      Module.Basis.constr_basis] at hc
    rw [Module.Basis.span_apply] at hc
    exact hc
  change ((Additive.toMul (h (v s)) : Kˣ) : K) = c s
  rw [hs]
  rfl

/-- A single nonidentity character of the split torus takes every nonzero value
at some `K`-point, over an algebraically closed field. -/
theorem exists_torusPoint_character_value [IsAlgClosed K]
    (α : M) (hα : α ≠ 1) (c : K) (hc : c ≠ 0) :
    ∃ t : WithConv (MonoidAlgebra K M →ₐ[K] K),
      t.ofConv (MonoidAlgebra.single α 1) = c := by
  have hli : LinearIndependent ℤ (fun _ : Unit => Multiplicative.toAdd α) := by
    rw [linearIndependent_unique_iff]
    simpa using hα
  obtain ⟨t, ht⟩ := exists_torusPoint_character_values (K := K)
    (fun _ : Unit => α) hli (fun _ => Units.mk0 c hc)
  exact ⟨t, ht ()⟩

end Characters

end ReductiveGroups
