module

public import SchubertCounting.Paper.CountingPerturbEquivariantResidue
public import SchubertCounting.Paper.CountingSpanValue
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Oscillation
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.GroupTheory.Complement
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Order.Filter.AtTopBot.Floor
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.Separation.CountableSeparatingOn

/-! # The complex residue field survives an algebraic extension -/

@[expose] public section

namespace Counting

open Polynomial
open scoped Polynomial

variable {F E : Type*} [Field F] [Field E] [Algebra ℂ F] [Algebra ℂ E] [Algebra F E]
  [IsScalarTower ℂ F E] [Algebra.IsAlgebraic F E]

omit [Algebra ℂ F] [Algebra ℂ E] [Algebra F E] [IsScalarTower ℂ F E] [Algebra.IsAlgebraic F E] in
/-- Evaluating a polynomial of positive-value coefficients at an integral point gives
a positive-value result. -/
private theorem eval_pos_of_coeff_pos (ν : AddValuation E (WithTop ℝ)) (P : E[X])
    (hP : ∀ i, 0 < ν (P.coeff i)) {x : E} (hx : 0 ≤ ν x) : 0 < ν (P.eval x) := by
  classical
  by_cases hp : P = 0
  · simp [hp]
  let f (i : ℕ) := ν (P.coeff i * x ^ i)
  have hh : P.support.Nonempty := support_nonempty.mpr hp
  have hpos (i : ℕ) : 0 < f i := by
    dsimp only [f]
    rw [AddValuation.map_mul, AddValuation.map_pow]
    exact add_pos_of_pos_of_nonneg (hP i) (nsmul_nonneg hx _)
  have hmin : 0 < P.support.inf' hh f := (Finset.lt_inf'_iff _).mpr fun i _ => hpos i
  apply hmin.trans_le
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  exact ν.map_le_sum fun i hi => Finset.inf'_le f hi

/-- Every integral element of an algebraic valued extension is congruent to a complex
constant if the base residue field is complex. -/
theorem ComplexResidue.of_algebraic_extension
    {v : AddValuation F (WithTop ℝ)} {ν : AddValuation E (WithTop ℝ)}
    (hv : ComplexResidue v) (hExt : ∀ x, ν (algebraMap F E x) = v x) :
    ComplexResidue ν := by
  classical
  have hc (c : ℂ) (h : c ≠ 0) : ν (algebraMap ℂ E c) = 0 := by
    rw [IsScalarTower.algebraMap_apply ℂ F E, hExt, hv.val_const _ h]
  refine ⟨hc, fun x hx => ?_⟩
  obtain ⟨P, hPn, hPx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) x
  have hSupport : P.support.Nonempty := support_nonempty.mpr hPn
  obtain ⟨k, hk, hkMin⟩ := Finset.exists_mem_eq_inf' hSupport (fun i => v (P.coeff i))
  have hkNZ : P.coeff k ≠ 0 := mem_support_iff.mp hk
  let Q := C (P.coeff k)⁻¹ * P
  have hQk : Q.coeff k = 1 := by
    change (C (P.coeff k)⁻¹ * P).coeff k = 1
    rw [coeff_C_mul, inv_mul_cancel₀ hkNZ]
  have hQx : aeval x Q = 0 := by rw [show Q = C (P.coeff k)⁻¹ * P from rfl, map_mul, hPx, mul_zero]
  have hQI (i : ℕ) : 0 ≤ v (Q.coeff i) := by
    change 0 ≤ v ((C (P.coeff k)⁻¹ * P).coeff i)
    rw [coeff_C_mul]
    by_cases hi : P.coeff i = 0
    · simp [hi]
    have hle : v (P.coeff k) ≤ v (P.coeff i) := by
      rw [← hkMin]
      exact Finset.inf'_le _ (mem_support_iff.mpr hi)
    rw [← coe_val0 v hkNZ, ← coe_val0 v hi, WithTop.coe_le_coe] at hle
    rw [← coe_val0 v (mul_ne_zero (inv_ne_zero hkNZ) hi),
      val0_mul v (inv_ne_zero hkNZ) hi, val0_inv v hkNZ]
    exact WithTop.coe_le_coe.mpr (by linarith)
  let R : (valInt v)[X] := ∑ i ∈ Q.support, Polynomial.monomial i ⟨Q.coeff i, hQI i⟩
  have hR : R.map (valInt v).subtype = Q := by
    unfold R
    rw [Polynomial.map_sum]
    conv_rhs => rw [Q.as_sum_support]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.map_monomial]
    rfl
  have hRcoeff (i : ℕ) : ((R.coeff i : valInt v) : F) = Q.coeff i := by
    have he := congrArg (fun P : F[X] => P.coeff i) hR
    rw [Polynomial.coeff_map] at he
    exact he
  let S := R.map hv.residue
  have hSn : S ≠ 0 := by
    have hOne : R.coeff k = 1 := Subtype.ext ((hRcoeff k).trans hQk)
    have hOne' : S.coeff k = 1 := by
      change (R.map hv.residue).coeff k = 1
      rw [Polynomial.coeff_map, hOne, map_one]
    intro he
    rw [he, coeff_zero] at hOne'
    exact zero_ne_one hOne'
  let S₀ := S.map (algebraMap ℂ E)
  let Q₀ := Q.map (algebraMap F E)
  have hCoeff (i : ℕ) : 0 < ν ((S₀ - Q₀).coeff i) := by
    have h := hv.residue_spec (R.coeff i)
    change 0 < ν ((S.map (algebraMap ℂ E) - Q.map (algebraMap F E)).coeff i)
    simp only [Polynomial.coeff_sub, Polynomial.coeff_map, S]
    rw [IsScalarTower.algebraMap_apply ℂ F E, ← map_sub, hExt,
      ← neg_sub, AddValuation.map_neg, ← hRcoeff]
    exact h
  have hSx : 0 < ν (aeval x S) := by
    have h := eval_pos_of_coeff_pos ν (S₀ - Q₀) hCoeff hx
    rw [eval_sub] at h
    change 0 < ν ((S.map (algebraMap ℂ E)).eval x - (Q.map (algebraMap F E)).eval x) at h
    simpa only [eval_map_algebraMap, hQx, sub_zero] using h
  have hSFact : aeval x S = algebraMap ℂ E S.leadingCoeff *
      (S.roots.map fun c => x - algebraMap ℂ E c).prod := by
    conv_lhs => rw [(IsAlgClosed.splits S).eq_prod_roots]
    simp [Polynomial.eval₂_multiset_prod, Polynomial.aeval_def]
  by_contra hNo
  have hNo' (c : ℂ) : ν (x - algebraMap ℂ E c) ≤ 0 :=
    le_of_not_gt (fun h => hNo ⟨c, h⟩)
  have hprod (s : Multiset ℂ) : ν ((s.map fun c => x - algebraMap ℂ E c).prod) ≤ 0 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, AddValuation.map_mul]
      exact add_nonpos (hNo' a) ih
  rw [hSFact, AddValuation.map_mul, hc _ (leadingCoeff_ne_zero.mpr hSn), zero_add] at hSx
  exact (not_lt_of_ge (hprod S.roots)) hSx

end Counting
