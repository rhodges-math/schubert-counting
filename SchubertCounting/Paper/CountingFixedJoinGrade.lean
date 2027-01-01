module

public import SchubertCounting.Paper.CountingRankDigitWeight
public import SchubertCounting.Paper.CountingPerturbGauss
public import Mathlib.RingTheory.HahnSeries.Valuation

/-! # Multidegree shifts and the one-sided change in Gauss order -/

@[expose] public section

namespace Counting.FixedJoin

open MvPolynomial Finset HahnSeries

variable {k σ : Type*} [Field k]

/-- Scale each active variable by a specified power of the Laurent variable. -/
noncomputable def gradeScale (w : σ → ℤ) :
    MvPolynomial σ (LaurentSeries k) →+* MvPolynomial σ (LaurentSeries k) :=
  eval₂Hom MvPolynomial.C fun i => MvPolynomial.C (single (w i) (1 : k)) * MvPolynomial.X i

/-- A monomial is shifted by its weighted degree. -/
theorem gradeScale_monomial (w : σ → ℤ) (d : σ →₀ ℕ) (c : LaurentSeries k) :
    gradeScale w (monomial d c) =
      monomial d (single (CostChange.monoWt w d) (1 : k) * c) := by
  classical
  rw [gradeScale, coe_eval₂Hom, eval₂_monomial, monomial_eq, Finsupp.prod, Finsupp.prod]
  simp_rw [mul_pow, ← map_pow MvPolynomial.C, HahnSeries.single_pow]
  rw [Finset.prod_mul_distrib, ← map_prod, CostChange.prod_single_laurent]
  simp only [one_pow, prod_const_one]
  rw [← mul_assoc, ← map_mul, mul_comm c]
  rfl

/-- Scaling active variables changes a whole multidegree component by a single shift. -/
theorem coeff_gradeScale (w : σ → ℤ) (P : MvPolynomial σ (LaurentSeries k)) (m : σ →₀ ℕ) :
    (gradeScale w P).coeff m =
      single (CostChange.monoWt w m) (1 : k) * P.coeff m := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single_of_mem m hm]
    · rw [gradeScale_monomial, coeff_monomial, ite_eq_left rfl]
    · intro j _ hj
      rw [gradeScale_monomial, coeff_monomial, ite_eq_right (Ne.symm hj)]
  · rw [notMem_support_iff.mp hm, mul_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjm : j ≠ m := fun h => hm (h ▸ hj)
    rw [gradeScale_monomial, coeff_monomial, ite_eq_right (Ne.symm hjm)]

/-- When the affine constant is scaled too, factor that scaling out and subtract its
exponent from all the active variable shifts. -/
noncomputable def affineGradeScale (r : ℕ) (b : Bool) (w : σ → Bool)
    (P : MvPolynomial σ (LaurentSeries k)) : MvPolynomial σ (LaurentSeries k) :=
  MvPolynomial.C (single ((b.toNat : ℤ) * r) (1 : k)) *
    gradeScale (fun i => (w i).toNat - (b.toNat : ℤ)) P

private theorem affineGradeShift_eq (r : ℕ) (b : Bool) (w : σ → Bool) (m : σ →₀ ℕ) :
    (b.toNat : ℤ) * r + CostChange.monoWt (fun i => (w i).toNat - (b.toNat : ℤ)) m =
      CostChange.monoWt (fun i => (w i).toNat) m +
        (b.toNat : ℤ) * ((r : ℤ) - (m.sum fun _ n => n : ℕ)) := by
  classical
  have hs :
      CostChange.monoWt (fun i => (w i).toNat - (b.toNat : ℤ)) m =
        CostChange.monoWt (fun i => (w i).toNat) m -
          (b.toNat : ℤ) * (m.sum fun _ n => n : ℕ) := by
    simp only [CostChange.monoWt, Finsupp.sum, Nat.cast_sum, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

/-- Factoring out the scaled constant assigns the expected nonnegative shift to each
active multidegree within the degree bound. -/
theorem affineGradeShift_bounds (r : ℕ) (b : Bool) (w : σ → Bool) (m : σ →₀ ℕ)
    (hm : m.sum (fun _ n => n) ≤ r) :
    let j : ℤ := (b.toNat : ℤ) * r +
      CostChange.monoWt (fun i => (w i).toNat - (b.toNat : ℤ)) m
    0 ≤ j ∧ j ≤ r := by
  have hp : 0 ≤ CostChange.monoWt (fun i => (w i).toNat) m := by
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hu : CostChange.monoWt (fun i => (w i).toNat) m ≤ (m.sum fun _ n => n : ℕ) := by
    simp only [CostChange.monoWt, Finsupp.sum, Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => by
      cases w i <;> simp
  dsimp only
  rw [affineGradeShift_eq]
  have hi : ((m.sum fun _ n => (n : ℕ) : ℕ) : ℤ) ≤ r := by exact_mod_cast hm
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, zero_mul,
    one_mul, add_zero] <;> omega

/-- A single shifted coefficient is used for each multidegree of the scaled polynomial. -/
theorem coeff_affineGradeScale (r : ℕ) (b : Bool) (w : σ → Bool)
    (P : MvPolynomial σ (LaurentSeries k)) (m : σ →₀ ℕ) :
    (affineGradeScale r b w P).coeff m =
      single ((b.toNat : ℤ) * r +
        CostChange.monoWt (fun i => (w i).toNat - (b.toNat : ℤ)) m) (1 : k) * P.coeff m := by
  rw [affineGradeScale, coeff_C_mul, coeff_gradeScale, ← mul_assoc,
      HahnSeries.single_mul_single, one_mul]

/-- The scaling leaves the monomial support unchanged. Its increase in Gauss order lies
between zero and the degree bound. -/
theorem affineGradeScale_gauss (r : ℕ) (b : Bool) (w : σ → Bool)
    (P : MvPolynomial σ (LaurentSeries k)) (hd : P.totalDegree ≤ r) :
    let Q := affineGradeScale r b w P
    Q.support = P.support ∧ gaussFun (addVal ℤ k) P ≤ gaussFun (addVal ℤ k) Q ∧
      gaussFun (addVal ℤ k) Q ≤ gaussFun (addVal ℤ k) P + (r : ℤ) := by
  let Q := affineGradeScale r b w P
  let shift := fun m : σ →₀ ℕ => (b.toNat : ℤ) * r +
    CostChange.monoWt (fun i => (w i).toNat - (b.toNat : ℤ)) m
  have hcoeff (m : σ →₀ ℕ) : Q.coeff m = single (shift m) (1 : k) * P.coeff m :=
    coeff_affineGradeScale r b w P m
  have hSupport : Q.support = P.support := by
    ext m
    rw [mem_support_iff, mem_support_iff, hcoeff]
    exact mul_ne_zero_iff_left (HahnSeries.single_ne_zero (one_ne_zero : (1 : k) ≠ 0))
  have hv (m : σ →₀ ℕ) : addVal ℤ k (Q.coeff m) = (shift m : WithTop ℤ) +
      addVal ℤ k (P.coeff m) := by
    rw [hcoeff, AddValuation.map_mul, addVal_apply, orderTop_single (one_ne_zero : (1 : k) ≠ 0)]
  have hh (m : σ →₀ ℕ) (hm : m ∈ P.support) : 0 ≤ shift m ∧ shift m ≤ r :=
    affineGradeShift_bounds r b w m ((le_totalDegree hm).trans hd)
  refine ⟨hSupport, le_gaussFun_iff.mpr fun m => ?_, ?_⟩
  · by_cases hm : m ∈ P.support
    · rw [hv]
      simpa only [zero_add] using add_le_add
        (WithTop.coe_nonneg.mpr (hh m hm).1) (gaussFun_le_coeff (v := addVal ℤ k) P m)
    · rw [hcoeff, notMem_support_iff.mp hm, mul_zero, AddValuation.map_zero]
      exact le_top
  · by_cases hP : P = 0
    · rw [hP, gaussFun_zero, top_add]
      exact le_top
    · obtain ⟨m, hm, hmin⟩ := exists_coeff_eq_gaussFun (v := addVal ℤ k) hP
      refine (gaussFun_le_coeff Q m).trans ?_
      rw [hv, hmin, add_comm (shift m : WithTop ℤ)]
      exact add_le_add le_rfl (WithTop.coe_le_coe.mpr (hh m hm).2)

end Counting.FixedJoin
