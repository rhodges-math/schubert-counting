module

public import SchubertCounting.Paper.CountingSpanValue
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Batteries.Data.List.Count
public import Init.Data.Repr
public import Lean.Compiler.IR.CompilerM
public import Lean.Meta.Tactic.Simp.Rewrite
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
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
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Topology.WithTopology

/-! # Monomial reduction of a scaled polynomial -/

@[expose] public section

namespace Counting

open MvPolynomial Finset

variable {k K σ Γ₀ : Type*} [Field k] [Field K] [Algebra k K]
  [LinearOrderedCommGroupWithZero Γ₀]

/-- The coefficient obtained on scaling the variables of a polynomial by `r`. -/
noncomputable def residueScaledCoeff (r : σ → K) (P : MvPolynomial σ k)
    (m : σ →₀ ℕ) : K :=
  aeval r (monomial m (P.coeff m))

/-- When the monomials have distinct values, division by the evaluation at the scaling
tuple gives an integral polynomial with a single monomial of coefficient one on reduction. -/
theorem exists_monomial_reduction (v : Valuation K Γ₀) (r : σ → K)
    (P : MvPolynomial σ k) (hP : P ≠ 0)
    (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1)
    (hDistinct : Function.Injective fun m : σ →₀ ℕ => v (m.prod fun i n => r i ^ n)) :
    ∃ m ∈ P.support,
      (∀ i ∈ P.support, i ≠ m → v (residueScaledCoeff r P i) < v (residueScaledCoeff r P m)) ∧
      aeval r P ≠ 0 ∧ ∃ Q : MvPolynomial σ v.valuationSubring,
        Q.map (algebraMap v.valuationSubring K) =
          ∑ i ∈ P.support, monomial i (residueScaledCoeff r P i / aeval r P) ∧
        Q.map (IsLocalRing.residue v.valuationSubring) = monomial m 1 := by
  classical
  let f := residueScaledCoeff r P
  let y : K := aeval r P
  have hy : y = ∑ i ∈ P.support, f i := by
    simpa only [f, residueScaledCoeff, map_sum] using congrArg (aeval r) P.as_sum
  have hc (i) (hi : i ∈ P.support) : f i ≠ 0 := by
    dsimp only [f]
    rw [residueScaledCoeff, aeval_monomial]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap k K).injective).mpr (mem_support_iff.mp hi))
      (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hr j))
  have hValue (i) (hi : i ∈ P.support) : v (f i) = v (i.prod fun j n => r j ^ n) := by
    dsimp only [f]
    rw [residueScaledCoeff, aeval_monomial, v.map_mul,
      hConst _ (mem_support_iff.mp hi), one_mul]
  have hs : P.support.Nonempty := support_nonempty.mpr hP
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun i => v (f i))
  have hle (i) (hi : i ∈ P.support) : v (f i) ≤ v (f m) :=
    (Finset.le_sup' (fun i => v (f i)) hi).trans_eq hmax
  have hlt (i) (hi : i ∈ P.support) (hne : i ≠ m) : v (f i) < v (f m) :=
    lt_of_le_of_ne (hle i hi) fun h =>
      hne (hDistinct ((hValue i hi).symm.trans (h.trans (hValue m hm))))
  have hvy : v y = v (f m) := by
    rw [hy]
    exact v.map_sum_eq_of_lt hm fun i hi =>
      hlt i (Finset.mem_sdiff.mp hi).1 fun h => (Finset.mem_sdiff.mp hi).2 (by simp [h])
  have hy0 : y ≠ 0 := v.ne_zero_iff.mp (hvy.trans_ne (v.ne_zero_iff.mpr (hc m hm)))
  have hv0 : 0 < v y := pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hy0)
  let c (i : σ →₀ ℕ) (hi : i ∈ P.support) : v.valuationSubring :=
    ⟨f i / y, by
      change v (f i / y) ≤ 1
      rw [v.map_div, div_le_one₀ hv0, hvy]
      exact hle i hi⟩
  let Q : MvPolynomial σ v.valuationSubring :=
    ∑ i ∈ P.support.attach, monomial i.val (c i.val i.property)
  refine ⟨m, hm, hlt, hy0, Q, ?_, ?_⟩
  · dsimp only [Q]
    rw [map_sum, ← Finset.sum_attach P.support (fun i => monomial i (f i / y))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.map_monomial]
    rfl
  · have hzero (i) (hi : i ∈ P.support) (hne : i ≠ m) :
        IsLocalRing.residue v.valuationSubring (c i hi) = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff]
      change v (f i / y) < 1
      rw [v.map_div, div_lt_one₀ hv0, hvy]
      exact hlt i hi hne
    have htop : IsLocalRing.residue v.valuationSubring (c m hm) = 1 := by
      rw [← sub_eq_zero, ← map_one (IsLocalRing.residue v.valuationSubring),
        ← map_sub, IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff]
      change v (f m / y - 1) < 1
      have he : f m / y - 1 = (f m - y) / y := by rw [sub_div, div_self hy0]
      have htail : f m - y = -(∑ i ∈ P.support.erase m, f i) := by
        rw [hy, ← Finset.add_sum_erase P.support f hm]
        exact sub_add_cancel_left _ _
      rw [he, v.map_div, div_lt_one₀ hv0, htail, v.map_neg, hvy]
      exact v.map_sum_lt' (hvy ▸ hv0) fun i hi =>
        hlt i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
    dsimp only [Q]
    rw [map_sum, Finset.sum_eq_single ⟨m, hm⟩]
    · rw [MvPolynomial.map_monomial, htop]
    · intro i _ hi
      rw [MvPolynomial.map_monomial, hzero i.val i.property (fun h => hi (Subtype.ext h)),
        monomial_zero]
    · exact fun h => (h (Finset.mem_attach _ _)).elim

section IndependentValues

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Module ℚ Γ] [Fintype σ]

/-- Independent variable values make the monomial values distinct, in the value group of
any rank. -/
theorem valuedMonomials_injective (ν : AddValuation K (WithTop Γ)) (r : σ → K)
    (hr : ∀ i, r i ≠ 0) (hW : LinearIndependent ℚ (fun i => val0 ν (r i))) :
    Function.Injective (fun m : σ →₀ ℕ => ν.toValuation (m.prod fun i a => r i ^ a)) := by
  classical
  have hval (m : σ →₀ ℕ) :
      ν (m.prod fun i a => r i ^ a) = (↑(∑ i, m i • val0 ν (r i)) : WithTop Γ) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have h (s : Finset σ) :
        ν (∏ i ∈ s, r i ^ m i) = (↑(∑ i ∈ s, m i • val0 ν (r i)) : WithTop Γ) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, ν.map_mul, ν.map_pow,
          ih, WithTop.coe_add, WithTop.coe_nsmul, coe_val0 ν (hr i)]
    exact h univ
  intro a b hab
  have hab' : ν (a.prod fun i n => r i ^ n) = ν (b.prod fun i n => r i ^ n) := hab
  rw [hval, hval, WithTop.coe_inj] at hab'
  simp only [← Nat.cast_smul_eq_nsmul ℚ] at hab'
  have h : ∑ i, ((a i : ℚ) - b i) • val0 ν (r i) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hab'
  have hcoord := Fintype.linearIndependent_iff.mp hW _ h
  ext i
  exact_mod_cast sub_eq_zero.mp (hcoord i)

/-- At independent additive values, scaling by the given tuple and dividing by the original
evaluation reduces the polynomial to its unique monomial of least value. -/
theorem monomial_reduction_independent (ν : AddValuation K (WithTop Γ)) (r : σ → K)
    (P : MvPolynomial σ k) (hP : P ≠ 0)
    (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (r i))) :
    ∃ m ∈ P.support,
      (∀ i ∈ P.support, i ≠ m → ν (residueScaledCoeff r P m) < ν (residueScaledCoeff r P i)) ∧
      aeval r P ≠ 0 ∧ ∃ Q : MvPolynomial σ ν.toValuation.valuationSubring,
        Q.map (algebraMap ν.toValuation.valuationSubring K) =
          ∑ i ∈ P.support, monomial i (residueScaledCoeff r P i / aeval r P) ∧
        Q.map (IsLocalRing.residue ν.toValuation.valuationSubring) = monomial m 1 :=
  exists_monomial_reduction ν.toValuation r P hP hr hConst (valuedMonomials_injective ν r hr hW)

end IndependentValues

end Counting
