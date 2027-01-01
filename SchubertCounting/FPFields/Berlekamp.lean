module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.Polynomial.FieldDivision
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
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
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
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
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
# Splitting a squarefree polynomial by the fixed space of the `p`-th power map

Let `K` be a field of characteristic `p` and `f` a monic polynomial over `K` of positive degree.
An element `g mod f` of `K[X]/(f)` is fixed by the `p`-th power map when `f ∣ g^p - g`.
* `FPFields.exists_proper_gcd`: if such an element is not in `𝔽_p` (indeed not a constant), then
  for one of the `p` scalars `s ∈ 𝔽_p` the monic greatest common divisor of `g - s` and `f` is a
  proper factor of positive degree. (Since `∏ₛ (g - s) = g^p - g` is divisible by `f`, not all
  of these gcds are `1`, and none is `f`.)
* `FPFields.exists_fixed_of_not_irreducible`: if `f` is squarefree and not irreducible, a
  fixed element outside the constants exists (an idempotent from a coprime factorization
  `f = a b`, by the Chinese remainder theorem).

So the fixed space is `𝔽_p` exactly when `f` is irreducible, and otherwise it splits `f`.
-/

@[expose] public section

namespace FPFields

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [DecidableEq K]

/-- `X^p - X` is the product of the `X - s`, `s ∈ 𝔽_p`. -/
theorem prod_X_sub_C_zmod : ∏ s : ZMod p, (X - C s) = (X ^ p - X : (ZMod p)[X]) := by
  have hp1 : 1 < p := hp.out.one_lt
  have hmon : (X ^ p - X : (ZMod p)[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp1)
  have hroots := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [ZMod.card] at hroots
  have hcard : (X ^ p - X : (ZMod p)[X]).roots.card = (X ^ p - X : (ZMod p)[X]).natDegree := by
    rw [hroots, natDegree_X_pow_sub_X hp1, Finset.card_val,
      Finset.card_univ, ZMod.card]
  have := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard
  rw [hroots] at this
  rw [← this, Finset.prod_eq_multiset_prod]

omit [DecidableEq K] in
/-- `∏ₛ (g - s) = g^p - g` over `𝔽_p`. -/
theorem prod_sub_C_eq (g : K[X]) :
    ∏ s : ZMod p, (g - C (algebraMap (ZMod p) K s)) = g ^ p - g := by
  have h := congrArg (aeval g) (prod_X_sub_C_zmod (p := p))
  rw [map_prod, map_sub, map_pow, aeval_X] at h
  rw [← h]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [map_sub, aeval_X, aeval_C, Polynomial.algebraMap_apply]

/-- **A fixed element outside the constants splits `f`**: for some `s ∈ 𝔽_p` the monic gcd of
`g - s` and `f` has degree strictly between `0` and `deg f`. -/
theorem exists_proper_gcd {f : K[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree) (g : K[X])
    (hfix : f ∣ g ^ p - g) (hnot : ∀ c : K, ¬ f ∣ g - C c) :
    ∃ s : ZMod p,
      0 < (normalize (EuclideanDomain.gcd (g - C (algebraMap (ZMod p) K s)) f)).natDegree
      ∧ (normalize (EuclideanDomain.gcd (g - C (algebraMap (ZMod p) K s)) f)).natDegree <
        f.natDegree := by
  by_contra H0
  have H : ∀ s : ZMod p,
      0 < (normalize (EuclideanDomain.gcd (g - C (algebraMap (ZMod p) K s)) f)).natDegree →
        f.natDegree ≤
          (normalize (EuclideanDomain.gcd (g - C (algebraMap (ZMod p) K s)) f)).natDegree :=
    fun s hs => by
      by_contra h
      exact H0 ⟨s, hs, by omega⟩
  have hf0 : f ≠ 0 := hf.ne_zero
  have hcop : ∀ s : ZMod p, IsCoprime (g - C (algebraMap (ZMod p) K s)) f := by
    intro s
    set a := g - C (algebraMap (ZMod p) K s)
    have hd : normalize (EuclideanDomain.gcd a f) ∣ f :=
      (normalize_dvd_iff).mpr (EuclideanDomain.gcd_dvd_right a f)
    have hd0 : normalize (EuclideanDomain.gcd a f) ≠ 0 := by
      rw [Ne, normalize_eq_zero]
      intro h0
      exact hf0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
    rcases Nat.eq_zero_or_pos (normalize (EuclideanDomain.gcd a f)).natDegree with h0 | hpos
    · rw [← EuclideanDomain.gcd_isUnit_iff, ← normalize_eq_one]
      have hmon : (normalize (EuclideanDomain.gcd a f)).Monic := monic_normalize
        (fun h => hd0 (by rw [h, normalize_zero]))
      exact eq_one_of_monic_natDegree_zero hmon h0
    · exfalso
      have hle : f.natDegree ≤ (normalize (EuclideanDomain.gcd a f)).natDegree := H s hpos
      have hle' := natDegree_le_of_dvd hd hf0
      obtain ⟨q, hq⟩ := hd
      have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hf0 hq
      have hdq := congrArg natDegree hq
      rw [natDegree_mul hd0 hq0] at hdq
      have hqdeg : q.natDegree = 0 := by omega
      have hqu : IsUnit q := by
        rw [eq_C_of_natDegree_eq_zero hqdeg]
        refine isUnit_C.mpr (IsUnit.mk0 _ fun h => hq0 ?_)
        rw [eq_C_of_natDegree_eq_zero hqdeg, h, C_0]
      apply hnot (algebraMap (ZMod p) K s)
      have : f ∣ normalize (EuclideanDomain.gcd a f) := by
        obtain ⟨u, hu⟩ := hqu
        refine ⟨↑u⁻¹, ?_⟩
        conv_rhs => rw [hq, ← hu]
        rw [mul_assoc, Units.mul_inv, mul_one]
      exact this.trans ((normalize_dvd_iff).mpr (EuclideanDomain.gcd_dvd_left a f))
  have hprod : IsCoprime (∏ s : ZMod p, (g - C (algebraMap (ZMod p) K s))) f :=
    IsCoprime.prod_left fun s _ => hcop s
  rw [prod_sub_C_eq] at hprod
  have hu : IsUnit f := hprod.isUnit_of_dvd' hfix (dvd_refl f)
  exact absurd (natDegree_eq_zero_of_isUnit hu) (by omega)

omit hp [Algebra (ZMod p) K] [DecidableEq K] in
/-- `f ∣ g^2 - g` gives `f ∣ g^n - g` for every `n ≥ 1`. -/
theorem dvd_pow_sub_of_idem {f g : K[X]} (h : f ∣ g ^ 2 - g) {n : ℕ} (hn : 0 < n) :
    f ∣ g ^ n - g := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have : g ^ (n + 1) - g = g * (g ^ n - g) + (g ^ 2 - g) := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right (ih h0) _) h

omit [Algebra (ZMod p) K] [DecidableEq K] in
/-- **A squarefree polynomial which is not irreducible has a fixed element outside the
constants**: `g = u a` for a coprime factorization `f = a b` and `u a + v b = 1`. -/
theorem exists_fixed_of_not_irreducible {f : K[X]} (hsq : Squarefree f)
    (hdeg : 0 < f.natDegree) (hirr : ¬ Irreducible f) :
    ∃ g : K[X], f ∣ g ^ p - g ∧ ∀ c : K, ¬ f ∣ g - C c := by
  have hfu : ¬ IsUnit f := fun hu => absurd (natDegree_eq_zero_of_isUnit hu) (by omega)
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, f = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    by_contra hne
    exact hirr ⟨hfu, fun ⦃a b⦄ hab => by
      by_contra h
      exact hne ⟨a, b, hab, fun ha => h (Or.inl ha), fun hb => h (Or.inr hb)⟩⟩
  have hf0 : f ≠ 0 := fun h => by rw [h, natDegree_zero] at hdeg; omega
  have hcop : IsCoprime a b := by
    refine isCoprime_of_dvd a b (fun h => hf0 (by rw [hab, h.1, zero_mul])) fun z hz _ hza hzb => ?_
    have : z * z ∣ f := hab ▸ mul_dvd_mul hza hzb
    exact hz (hsq z this)
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨u * a, ?_, fun c hc => ?_⟩
  · have h2 : f ∣ (u * a) ^ 2 - u * a := by
      refine ⟨-(u * v), ?_⟩
      have : u * a - 1 = -(v * b) := by rw [← huv]; ring
      calc (u * a) ^ 2 - u * a = u * a * (u * a - 1) := by ring
        _ = f * -(u * v) := by rw [this, hab]; ring
    exact dvd_pow_sub_of_idem h2 hp.out.pos
  · have h2 : f ∣ (u * a) ^ 2 - u * a := dvd_pow_sub_of_idem
      (by
        refine ⟨-(u * v), ?_⟩
        have : u * a - 1 = -(v * b) := by rw [← huv]; ring
        calc (u * a) ^ 2 - u * a = u * a * (u * a - 1) := by ring
          _ = f * -(u * v) := by rw [this, hab]; ring) (n := 2) (by norm_num)
    have hC : f ∣ C (c * c - c) := by
      have h3 : f ∣ (u * a - C c) * (u * a + C c - 1) := dvd_mul_of_dvd_left hc _
      have : C (c * c - c) = ((u * a) ^ 2 - u * a) - (u * a - C c) * (u * a + C c - 1) := by
        simp only [C_sub, C_mul]; ring
      rw [this]
      exact dvd_sub h2 h3
    have hcc : c * c - c = 0 := by
      by_contra hne
      exact hfu (isUnit_of_dvd_unit hC (isUnit_C.mpr (IsUnit.mk0 _ hne)))
    have hc01 : c = 0 ∨ c = 1 := by
      have : c * (c - 1) = 0 := by rw [mul_sub, mul_one]; exact hcc
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases hc01 with rfl | rfl
    · rw [C_0, sub_zero] at hc
      have hb1 : b ∣ 1 := by
        rw [← huv]
        exact dvd_add ((Dvd.intro_left a hab.symm).trans hc) (dvd_mul_left b v)
      exact hb (isUnit_of_dvd_one hb1)
    · rw [C_1] at hc
      have ha1 : a ∣ 1 := by
        have h4 : a ∣ u * a - 1 := (Dvd.intro b hab.symm).trans hc
        have : (1 : K[X]) = u * a - (u * a - 1) := by ring
        rw [this]
        exact dvd_sub (dvd_mul_left a u) h4
      exact ha (isUnit_of_dvd_one ha1)

end FPFields
