module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.BigOperators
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Monic factors as unknowns

A monic polynomial of degree `p` is `X ^ p + ∑_{i < p} yᵢ X ^ i`. Treating the lower coefficients
of two monic factors of degrees `p` and `q` as unknowns, the identity `f * g = Q` for a monic `Q`
of degree `p + q` becomes a square system of `p + q` polynomial equations in `p + q` unknowns. This
is the system used to lift factorizations in the proof that the iterated Puiseux
fields are algebraically closed.
-/

@[expose] public section

namespace SeriesFields

open Polynomial

variable {S B : Type*} [CommRing S] [CommRing B] {p q : ℕ}

/-- The polynomial `∑_{i < p} yᵢ X ^ i`. -/
noncomputable def linOf (y : Fin p → S) : S[X] :=
  ∑ i : Fin p, C (y i) * X ^ (i : ℕ)

/-- The monic polynomial `X ^ p + ∑_{i < p} yᵢ X ^ i`. -/
noncomputable def monicOf (y : Fin p → S) : S[X] :=
  X ^ p + linOf y

/-- The coefficients of `∑ yᵢ Xⁱ` are the `yᵢ` below `p` and `0` above. -/
theorem coeff_linOf (y : Fin p → S) (n : ℕ) :
    (linOf y).coeff n = if h : n < p then y ⟨n, h⟩ else 0 := by
  simp only [linOf, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro i _ hi
      have : n ≠ (i : ℕ) := fun e => hi (Fin.ext e.symm)
      simp [this]
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    have : n ≠ (i : ℕ) := fun e => h (e ▸ i.2)
    simp [this]

/-- The polynomial `∑_{i<p} yᵢ Xⁱ` has degree below `p`. -/
theorem degree_linOf_lt (y : Fin p → S) : (linOf y).degree < p :=
  degree_sum_fin_lt y

/-- Mapping coefficients commutes with `∑ yᵢ Xⁱ`. -/
theorem map_linOf (φ : S →+* B) (y : Fin p → S) : (linOf y).map φ = linOf (φ ∘ y) := by
  simp [linOf, Polynomial.map_sum]

/-- The polynomial `∑ yᵢ Xⁱ` is additive in `y`. -/
theorem linOf_add (y z : Fin p → S) : linOf (y + z) = linOf y + linOf z := by
  simp [linOf, Finset.sum_add_distrib, add_mul]

/-- The polynomial `∑ yᵢ Xⁱ` is linear in `y`. -/
theorem linOf_mul_left (a : S) (y : Fin p → S) :
    linOf (fun i => a * y i) = C a * linOf y := by
  simp [linOf, Finset.mul_sum, mul_assoc]

/-- The polynomial `∑_{i<p} yᵢ Xⁱ` vanishes only for `y = 0`. -/
theorem linOf_eq_zero_iff (y : Fin p → S) : linOf y = 0 ↔ y = 0 := by
  refine ⟨fun h => funext fun i => ?_, fun h => by simp [h, linOf]⟩
  have := congrArg (·.coeff (i : ℕ)) h
  simpa [coeff_linOf] using this

/-- The polynomial `X^p + ∑_{i<p} yᵢ Xⁱ` is monic. -/
theorem monicOf_monic (y : Fin p → S) : (monicOf y).Monic :=
  monic_X_pow_add (degree_linOf_lt y)

/-- The polynomial `X^p + ∑_{i<p} yᵢ Xⁱ` has degree `p`. -/
theorem natDegree_monicOf [Nontrivial S] (y : Fin p → S) : (monicOf y).natDegree = p := by
  rw [monicOf, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]; exact degree_linOf_lt y

/-- Mapping coefficients commutes with `X^p + ∑ yᵢ Xⁱ`. -/
theorem map_monicOf (φ : S →+* B) (y : Fin p → S) : (monicOf y).map φ = monicOf (φ ∘ y) := by
  simp [monicOf, map_linOf]

/-- Perturbing the lower coefficients of `X^p + ∑ yᵢ Xⁱ` adds `∑ zᵢ Xⁱ`. -/
theorem monicOf_add (y z : Fin p → S) : monicOf (y + z) = monicOf y + linOf z := by
  rw [monicOf, monicOf, linOf_add, add_assoc]

/-- A monic polynomial of degree `p` is `monicOf` of its lower coefficients. -/
theorem eq_monicOf {f : S[X]} (hf : f.Monic) (hp : f.natDegree = p) :
    f = monicOf fun i : Fin p => f.coeff i := by
  subst hp
  conv_lhs => rw [hf.as_sum]
  rw [monicOf, linOf, Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i)]

variable (p q) in
/-- The equations `coeff_k (f * g - Q) = 0`, `k < p + q`, in the lower coefficients of monic
factors `f`, `g` of degrees `p`, `q`. -/
noncomputable def factorEquations (Q : S[X]) (v : Fin p ⊕ Fin q) :
    MvPolynomial (Fin p ⊕ Fin q) S :=
  ((monicOf fun i => MvPolynomial.X (Sum.inl i)) * (monicOf fun j => MvPolynomial.X (Sum.inr j)) -
    Q.map MvPolynomial.C).coeff (finSumFinEquiv v)

/-- Evaluating the factor equations gives the coefficients of `f g − Q`. -/
theorem eval₂_factorEquations (Q : S[X]) (ψ : S →+* B) (z : Fin p ⊕ Fin q → B)
    (v : Fin p ⊕ Fin q) :
    MvPolynomial.eval₂ ψ z (factorEquations p q Q v) =
      (monicOf (z ∘ Sum.inl) * monicOf (z ∘ Sum.inr) - Q.map ψ).coeff (finSumFinEquiv v) := by
  have hC : (MvPolynomial.eval₂Hom ψ z).comp MvPolynomial.C = ψ :=
    RingHom.ext fun a => by simp
  rw [factorEquations, ← MvPolynomial.coe_eval₂Hom, ← coeff_map, Polynomial.map_sub,
    Polynomial.map_mul, map_monicOf, map_monicOf, Polynomial.map_map, hC]
  simp only [Function.comp_def, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

/-- The factor equations at `z` are the coefficients of `f g − Q`. -/
theorem eval_factorEquations (Q : S[X]) (z : Fin p ⊕ Fin q → S) (v : Fin p ⊕ Fin q) :
    MvPolynomial.eval z (factorEquations p q Q v) =
      (monicOf (z ∘ Sum.inl) * monicOf (z ∘ Sum.inr) - Q).coeff (finSumFinEquiv v) := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, eval₂_factorEquations, Polynomial.map_id]

end SeriesFields
