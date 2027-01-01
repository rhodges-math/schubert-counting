module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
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
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-! # Laurent coordinate rings as polynomial open charts -/

@[expose] public section

namespace Counting

open AddMonoidAlgebra MvPolynomial

variable {ι : Type*}

/-- Take an ordinary exponent vector as a Laurent exponent vector. -/
def ordinaryLaurentExponent : (ι →₀ ℕ) →+ (ι → ℤ) where
  toFun m i := m i
  map_zero' := rfl
  map_add' a b := by ext i; simp

private theorem ordinaryLaurentExponent_injective :
    Function.Injective (ordinaryLaurentExponent (ι := ι)) := by
  intro a b h
  ext i
  have h' : (a i : ℤ) = (b i : ℤ) := congrFun h i
  exact_mod_cast h'

variable (R : Type*) [CommRing R]

/-- The inclusion of the polynomial algebra into the Laurent coordinate algebra. -/
noncomputable def polynomialToLaurent : MvPolynomial ι R →ₐ[R] AddMonoidAlgebra R (ι → ℤ) :=
  AddMonoidAlgebra.mapDomainAlgHom R R ordinaryLaurentExponent

/-- A polynomial monomial becomes the Laurent monomial with the same exponents. -/
theorem polynomialToLaurent_monomial (m : ι →₀ ℕ) (c : R) :
    polynomialToLaurent R (monomial m c) = single (ordinaryLaurentExponent m) c :=
  AddMonoidAlgebra.mapDomain_single

/-- Polynomial inclusion in the Laurent algebra is injective. -/
theorem polynomialToLaurent_injective : Function.Injective (polynomialToLaurent R (ι := ι)) :=
  AddMonoidAlgebra.mapDomain_injective ordinaryLaurentExponent_injective

variable [Fintype ι]

/-- The product of the coordinate variables becomes the all-ones Laurent monomial. -/
theorem polynomialToLaurent_variableProduct :
    polynomialToLaurent R (∏ i : ι, (X i : MvPolynomial ι R)) =
      single (1 : ι → ℤ) (1 : R) := by
  classical
  rw [map_prod]
  simp only [X, polynomialToLaurent_monomial, AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  congr 1
  ext j
  simp [ordinaryLaurentExponent, Finset.sum_apply, Finsupp.single_apply, eq_comm]

/-- The Laurent coordinate algebra is obtained from the polynomial algebra by inverting
the product of the coordinates. -/
theorem polynomialToLaurent_isLocalization :
    let _ := (polynomialToLaurent R (ι := ι)).toRingHom.toAlgebra
    IsLocalization.Away (∏ i : ι, (X i : MvPolynomial ι R)) (AddMonoidAlgebra R (ι → ℤ)) := by
  classical
  let P := MvPolynomial ι R
  let L := AddMonoidAlgebra R (ι → ℤ)
  let F := polynomialToLaurent R (ι := ι)
  let _ : Algebra P L := F.toRingHom.toAlgebra
  let u : P := ∏ i, X i
  have hu : F u = single (1 : ι → ℤ) (1 : R) := polynomialToLaurent_variableProduct R
  apply IsLocalization.Away.mk u
  · change IsUnit (F u)
    rw [hu]
    refine ⟨⟨single 1 1, single (-1) 1, ?_, ?_⟩, rfl⟩ <;>
      simp [AddMonoidAlgebra.one_def]
  · intro x
    let s := x.coeff.support
    let n := s.sup fun a => Finset.univ.sup fun i => (-a i).toNat
    let shift : ι → ℤ := fun _ => n
    let m (a : ι → ℤ) : ι →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun i => (a i + n).toNat
    have hm (a : ι → ℤ) (ha : a ∈ s) : ordinaryLaurentExponent (m a) = a + shift := by
      ext i
      have hi : (-a i).toNat ≤ n :=
        (Finset.le_sup (s := Finset.univ) (f := fun j => (-a j).toNat)
          (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun b : ι → ℤ => Finset.univ.sup fun j => (-b j).toNat) ha)
      have hNonneg : 0 ≤ a i + n := by omega
      simp [ordinaryLaurentExponent, m, shift, Int.toNat_of_nonneg hNonneg]
    have huPow : F u ^ n = single shift 1 := by
      rw [hu, AddMonoidAlgebra.single_pow, one_pow]
      congr 1
      ext i
      simp [shift]
    have hx : ∑ a ∈ s, single a (x.coeff a) = x := AddMonoidAlgebra.sum_coeff_single x
    refine ⟨n, ∑ a ∈ s, monomial (m a) (x.coeff a), ?_⟩
    change x * F u ^ n = F _
    rw [huPow, map_sum]
    conv_lhs => rw [← hx, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [single_mul_single, mul_one, polynomialToLaurent_monomial, hm a ha]
  · intro p q h
    have e : F p = F q := h
    exact ⟨0, by simp [polynomialToLaurent_injective R e]⟩

/-- Laurent coordinate algebras in finitely many variables are finitely presented. -/
theorem laurent_finitePresentation :
    Algebra.FinitePresentation R (AddMonoidAlgebra R (ι → ℤ)) := by
  let F := polynomialToLaurent R (ι := ι)
  let _ : Algebra (MvPolynomial ι R) (AddMonoidAlgebra R (ι → ℤ)) := F.toRingHom.toAlgebra
  let _ : IsScalarTower R (MvPolynomial ι R) (AddMonoidAlgebra R (ι → ℤ)) :=
    IsScalarTower.of_algebraMap_eq (fun r => (F.commutes r).symm)
  let _ : IsLocalization.Away (∏ i : ι, (X i : MvPolynomial ι R))
      (AddMonoidAlgebra R (ι → ℤ)) := polynomialToLaurent_isLocalization R
  exact Algebra.FinitePresentation.of_isLocalizationAway (∏ i : ι, (X i : MvPolynomial ι R))

/-- The multiplicative exponent-group presentation also gives a finitely presented
Laurent coordinate algebra. -/
theorem multiplicativeLaurent_finitePresentation :
    Algebra.FinitePresentation R (MonoidAlgebra R (Multiplicative (ι → ℤ))) :=
  (laurent_finitePresentation R).equiv (AddMonoidAlgebra.toMultiplicativeAlgEquiv R R _)

end Counting
