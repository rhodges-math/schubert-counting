module

public import SchubertCounting.Paper.CountingNormedTaylor
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Newton correction at the integral center

The fixed Jacobian inverse is integral when its determinant has norm one.
On a closed ball of radius at most one the Taylor estimate then bounds the
difference of two Newton corrections by the radius times their distance.
-/

@[expose] public section

namespace Counting.RealHensel

open Matrix MvPolynomial

variable {K σ : Type*} [NormedField K] [IsUltrametricDist K] [Fintype σ] [DecidableEq σ]

/-- Evaluation of an integral system at a tuple in the field. -/
noncomputable def evalSystem (F : σ → MvPolynomial σ (integers K)) (x : σ → K) : σ → K :=
  fun i => eval₂ (integers K).subtype x (F i)

/-- The Jacobian at an integral point, viewed as a field matrix. -/
noncomputable def fieldJacobian (F : σ → MvPolynomial σ (integers K)) (z : σ → integers K) :
    Matrix σ σ K :=
  (integers K).subtype.mapMatrix (SeriesFields.jacobianAt F z)

omit [Fintype σ] [DecidableEq σ] in
/-- Evaluation at an integral point commutes with passage to the field. -/
theorem evalSystem_coe (F : σ → MvPolynomial σ (integers K)) (z : σ → integers K) (i : σ) :
    evalSystem F (fun j => (z j : K)) i = (eval z (F i) : K) := by
  have h := MvPolynomial.hom_eval₂ (F i) (RingHom.id _) (integers K).subtype z
  simpa only [evalSystem, eval₂_id, RingHom.comp_id, Function.comp_apply,
      Subring.subtype_apply] using h.symm

/-- An integral Jacobian of determinant norm one has an integral inverse. -/
theorem norm_fieldJacobian_inv (F : σ → MvPolynomial σ (integers K)) (z : σ → integers K)
    (hJ : ‖(fieldJacobian F z).det‖ = 1) (i j : σ) : ‖((fieldJacobian F z)⁻¹) i j‖ ≤ 1 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv,
    hJ, inv_one, one_mul, fieldJacobian, ← RingHom.map_adjugate]
  exact ((SeriesFields.jacobianAt F z).adjugate i j).property

omit [DecidableEq σ] in
/-- A matrix with integral entries acts with norm at most one on the sup-norm space. -/
theorem norm_mulVec_le_of_integral (B : Matrix σ σ K) (hB : ∀ i j, ‖B i j‖ ≤ 1)
    (v : σ → K) : ‖B *ᵥ v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  rw [Matrix.mulVec, dotProduct]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro j _
  rw [norm_mul, ← one_mul ‖v‖]
  exact mul_le_mul (hB i j) (norm_le_pi_norm v j) (norm_nonneg _) zero_le_one

/-- Newton's correction on offsets from the center, with the Jacobian fixed at the center. -/
noncomputable def newtonCorrection (F : σ → MvPolynomial σ (integers K)) (z : σ → integers K)
    (x : σ → K) : σ → K :=
  x - (fieldJacobian F z)⁻¹ *ᵥ evalSystem F (fun i => (z i : K) + x i)

/-- Offsets in a closed integral ball contract at a rate no greater than its radius. -/
theorem norm_newtonCorrection_sub_le (F : σ → MvPolynomial σ (integers K))
    (z : σ → integers K) (hJ : ‖(fieldJacobian F z).det‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) {x y : σ → K} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖newtonCorrection F z x - newtonCorrection F z y‖ ≤ r * ‖x - y‖ := by
  let J := fieldJacobian F z
  let zx := fun j => (z j : K) + x j
  let zy := fun j => (z j : K) + y j
  have hNormAdd (v : σ → K) (hv : ‖v‖ ≤ r) (i : σ) : ‖(z i : K) + v i‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max (z i : K) (v i)).trans
      (max_le (z i).property (((norm_le_pi_norm v i).trans hv).trans hr₁))
  let X (i : σ) : integers K := ⟨zx i, hNormAdd x hx i⟩
  let Y (i : σ) : integers K := ⟨zy i, hNormAdd y hy i⟩
  have hδ (i : σ) : (X i : K) - (Y i : K) = (x - y) i := by
    change (z i : K) + x i - ((z i : K) + y i) = x i - y i
    ring
  have hyz (i : σ) : ‖((Y i - z i : integers K) : K)‖ ≤ r := by
    change ‖(z i : K) + y i - (z i : K)‖ ≤ r
    rw [add_sub_cancel_left]
    exact (norm_le_pi_norm y i).trans hy
  have hxy : ‖x - y‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hr).2
    intro i
    change ‖x i - y i‖ ≤ r
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max (x i) (-y i)).trans
      (max_le ((norm_le_pi_norm x i).trans hx)
          ((norm_neg (y i)).le.trans ((norm_le_pi_norm y i).trans hy)))
  let R := evalSystem F zx - evalSystem F zy - J *ᵥ (x - y)
  have hR : ‖R‖ ≤ r * ‖x - y‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hr (norm_nonneg _))).2
    intro i
    have hT := norm_taylor_error_le (F i) X Y z hr (norm_nonneg (x - y)) hxy hyz
      (fun j => by
        change ‖(X j : K) - (Y j : K)‖ ≤ ‖x - y‖
        rw [hδ j]
        exact norm_le_pi_norm (x - y) j)
    change ‖evalSystem F zx i - evalSystem F zy i - (J *ᵥ (x - y)) i‖ ≤ _
    rw [show evalSystem F zx i = (eval X (F i) : K) from evalSystem_coe F X i,
      show evalSystem F zy i = (eval Y (F i) : K) from evalSystem_coe F Y i]
    change ‖(integers K).subtype
      (eval X (F i) - eval Y (F i) - ∑ j, eval z (pderiv j (F i)) * (X j - Y j))‖ ≤ _ at hT
    simp only [map_sub, map_sum, map_mul, Subring.subtype_apply, hδ] at hT
    simpa only [J, fieldJacobian, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply,
      Matrix.map_apply, SeriesFields.jacobianAt_apply, Subring.subtype_apply] using hT
  have hJ' : ‖J.det‖ = 1 := hJ
  have hUnit : IsUnit J.det := isUnit_iff_ne_zero.mpr fun h =>
    (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa only [h, norm_zero] using hJ')
  have hd : newtonCorrection F z x - newtonCorrection F z y = -(J⁻¹ *ᵥ R) := by
    change (x - J⁻¹ *ᵥ evalSystem F zx) - (y - J⁻¹ *ᵥ evalSystem F zy) = _
    have hInv (v : σ → K) : J⁻¹ *ᵥ (J *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hUnit, Matrix.one_mulVec]
    simp only [R, Matrix.mulVec_sub, hInv]
    abel
  rw [hd, norm_neg]
  exact (norm_mulVec_le_of_integral J⁻¹ (norm_fieldJacobian_inv F z hJ) R).trans hR

end Counting.RealHensel
