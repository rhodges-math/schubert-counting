module

public import SchubertCounting.Paper.CountingNewtonCorrection
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Dynamics.FixedPoints.Topology

/-!
# Multivariate Newton lifting over a complete real-valued field

The fixed-Jacobian Newton map preserves a closed sup-norm ball inside the
open unit ball and is a contraction there. The same estimate proves
uniqueness throughout the open unit ball around the initial point.
-/

@[expose] public section

namespace Counting.RealHensel

open Set Metric Filter Matrix MvPolynomial

variable {K σ : Type*} [NormedField K] [IsUltrametricDist K] [Fintype σ] [DecidableEq σ]

private theorem newton_fixed_iff (F : σ → MvPolynomial σ (integers K)) (z : σ → integers K)
    (hJ : ‖(fieldJacobian F z).det‖ = 1) (v : σ → K) :
    newtonCorrection F z v = v ↔ evalSystem F (fun i => (z i : K) + v i) = 0 := by
  let J := fieldJacobian F z
  let f := evalSystem F (fun i => (z i : K) + v i)
  have hJ' : ‖J.det‖ = 1 := hJ
  have hUnit : IsUnit J.det := isUnit_iff_ne_zero.mpr fun h =>
    (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa only [h, norm_zero] using hJ')
  change v - J⁻¹ *ᵥ f = v ↔ f = 0
  constructor
  · intro h
    have hf := sub_eq_self.mp h
    calc f = J *ᵥ (J⁻¹ *ᵥ f) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hUnit, Matrix.one_mulVec]
      _ = 0 := by rw [hf, Matrix.mulVec_zero]
  · intro h
    rw [h, Matrix.mulVec_zero, sub_zero]

variable [CompleteSpace K]

/-- An integral polynomial system has a unique zero with the same
reduction as a point with vanishing residuals and unit Jacobian. -/
theorem existsUnique_integralSystem_zero_near
    (F : σ → MvPolynomial σ (integers K)) (z : σ → integers K)
    (hF : ∀ i, ‖evalSystem F (fun j => (z j : K)) i‖ < 1)
    (hJ : ‖(fieldJacobian F z).det‖ = 1) :
    ∃! x : σ → K, (∀ i, ‖x i - (z i : K)‖ < 1) ∧ evalSystem F x = 0 := by
  let center : σ → K := fun i => z i
  let r : NNReal := ‖evalSystem F center‖₊
  let g := newtonCorrection F z
  let ball := closedBall (0 : σ → K) (r : ℝ)
  have hr : (r : ℝ) < 1 := (pi_norm_lt_iff zero_lt_one).2 hF
  have hZero : ‖g 0‖ ≤ (r : ℝ) := by
    have hc : (fun i => (z i : K) + (0 : σ → K) i) = center := by
      funext i
      simp [center]
    dsimp only [g]
    rw [newtonCorrection, hc, zero_sub, norm_neg]
    exact norm_mulVec_le_of_integral _ (norm_fieldJacobian_inv F z hJ) _
  have hNorm {v : σ → K} (hv : v ∈ ball) : ‖v‖ ≤ (r : ℝ) := by
    simpa only [ball, mem_closedBall, dist_zero_right] using hv
  have hMaps : MapsTo g ball ball := by
    intro v hv
    have hV := hNorm hv
    have hErr : ‖g v - g 0‖ ≤ (r : ℝ) :=
      (norm_newtonCorrection_sub_le F z hJ r.coe_nonneg hr.le (x := v)
        (y := 0) hV (by simp)).trans (by
        rw [sub_zero]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hV.trans hr.le) r.coe_nonneg)
    have hs : ‖g v‖ ≤ (r : ℝ) := by
      apply (pi_norm_le_iff_of_nonneg r.coe_nonneg).2
      intro i
      have hn := (norm_le_pi_norm (g v - g 0) i).trans hErr
      have h0 := (norm_le_pi_norm (g 0) i).trans hZero
      change ‖g v i - g 0 i‖ ≤ (r : ℝ) at hn
      calc
        ‖g v i‖ = ‖(g v i - g 0 i) + g 0 i‖ := by rw [sub_add_cancel]
        _ ≤ max ‖g v i - g 0 i‖ ‖g 0 i‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ (r : ℝ) := max_le hn h0
    simpa only [ball, mem_closedBall, dist_zero_right] using hs
  have hContract : ContractingWith r (hMaps.restrict g ball ball) := by
    refine ⟨by exact_mod_cast hr, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (g (u : σ → K)) (g (v : σ → K)) ≤ (r : ℝ) * dist (u : σ → K) (v : σ → K)
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_newtonCorrection_sub_le F z hJ r.coe_nonneg hr.le (hNorm u.property)
      (hNorm v.property)
  have hBall : IsComplete ball := isClosed_closedBall.isComplete
  have h0 : (0 : σ → K) ∈ ball := mem_closedBall_self r.coe_nonneg
  obtain ⟨δ, hδ, hFixed, -⟩ := ContractingWith.exists_fixedPoint' hBall hMaps hContract h0
    (edist_ne_top _ _)
  have hδlt := (hNorm hδ).trans_lt hr
  refine ⟨fun i => (z i : K) + δ i, ⟨?_, (newton_fixed_iff F z hJ δ).mp hFixed.eq⟩, ?_⟩
  · intro i
    rw [add_sub_cancel_left]
    exact (norm_le_pi_norm δ i).trans_lt hδlt
  · intro w hw
    let e : σ → K := fun i => w i - (z i : K)
    have helt : ‖e‖ < 1 := (pi_norm_lt_iff zero_lt_one).2 hw.1
    have heF : g e = e := by
      apply (newton_fixed_iff F z hJ e).mpr
      have hArg : (fun i => (z i : K) + e i) = w := by
        funext i
        change (z i : K) + (w i - (z i : K)) = w i
        abel
      rw [hArg]
      exact hw.2
    let t := max ‖e‖ ‖δ‖
    have htl : t < 1 := max_lt helt hδlt
    have htn : 0 ≤ t := (norm_nonneg e).trans (le_max_left _ _)
    have heq := norm_newtonCorrection_sub_le F z hJ htn htl.le
      (le_max_left ‖e‖ ‖δ‖) (le_max_right ‖e‖ ‖δ‖)
    change ‖g e - g δ‖ ≤ t * ‖e - δ‖ at heq
    rw [heF, hFixed.eq] at heq
    have hn : ‖e - δ‖ = 0 := by
      by_contra hn
      have hp := lt_of_le_of_ne (norm_nonneg (e - δ)) (fun h => hn h.symm)
      exact (not_lt_of_ge heq) (mul_lt_of_lt_one_left hp htl)
    have heδ := sub_eq_zero.mp (norm_eq_zero.mp hn)
    funext i
    have h := congrFun heδ i
    change w i - (z i : K) = δ i at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

end Counting.RealHensel
