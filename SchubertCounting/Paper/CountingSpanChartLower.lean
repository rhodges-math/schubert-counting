module

public import SchubertCounting.Paper.CountingSpanChartWord

/-! # The lower factorization of the lifted chart word -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- A valid chart path moves each selected permutation to the right in the lifted action. -/
theorem rowDeodharLift_lower (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {σ : Equiv.Perm (Fin (m + 1))} {word : List (Fin m)} {steps : List DeodharStep}
    (h : DeodharValid σ word steps) (q : ℕ → K) :
    rowPermutationLift ν ψ m σ * rowDeodharLift ν ψ word steps q =
      rowLowerLift ν ψ (deodharLowerUnit σ word steps q) *
        rowPermutationLift ν ψ m (σ * deodharPerm (n := m + 1) word steps) := by
  let P := rowPermutationLift ν ψ m
  have hP := P.map_mul
  induction word generalizing σ steps q with
  | nil =>
    have hL : deodharLowerUnit σ [] steps q = 1 :=
      Units.ext (by rw [deodharLowerUnit_val, deodharLower]; rfl)
    simp [rowDeodharLift, deodharWordProduct, hL, rowLowerLift_one, deodharPerm]
  | cons i word ih =>
    cases steps with
    | nil =>
      have hL : deodharLowerUnit σ (i :: word) [] q = 1 :=
        Units.ext (by rw [deodharLowerUnit_val, deodharLower]; rfl)
      simp [rowDeodharLift, deodharWordProduct, hL, rowLowerLift_one, deodharPerm]
    | cons s steps =>
      let τ := σ * adjSwap (n := m + 1) i
      let q' := fun j => q (j + 1)
      cases s with
      | up =>
        have hL : deodharLowerUnit σ (i :: word) (.up :: steps) q =
            deodharLowerUnit τ word steps q := Units.ext (by simp only
              [deodharLowerUnit_val, deodharLower, τ])
        change P σ * (P (adjSwap (n := m + 1) i) * rowDeodharLift ν ψ word steps q) =
          rowLowerLift ν ψ (deodharLowerUnit σ (i :: word) (.up :: steps) q) *
            P (σ * (adjSwap (n := m + 1) i * deodharPerm (n := m + 1) word steps))
        rw [← mul_assoc, ← hP, hL, ih h.2 q, ← mul_assoc]
      | stay =>
        let C : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ :=
          shearMatrixUnit (fun e => (letterLeft_ne_letterRight (n := m + 1) i).symm
            (σ.injective e)) (q 0)
        have hc : IsLowerUni C.val := isLowerUni_shear h.1 _
        have hB : IsLowerUni (simpleLowerUnit (n := m + 1) i (q 0)).val :=
          isLowerUni_shear (by simp [letterLeft, letterRight, Fin.lt_def]) _
        have hC : permMatrixUnit K (m + 1) σ * simpleLowerUnit (n := m + 1) i (q 0) *
            (permMatrixUnit K (m + 1) σ)⁻¹ = C := shearMatrixUnit_conj_perm σ _ _
        have hmove := rowPermutationLift_mul_triangular ν ψ σ Fin.revPerm Fin.revPerm hC
          (rowOrderFactor_rev_upperUni hB).inUpperBorel
            (rowOrderFactor_rev_upperUni hc).inUpperBorel
        have hL : deodharLowerUnit σ (i :: word) (.stay :: steps) q =
            C * deodharLowerUnit σ word steps q' := Units.ext (by
              simp only [deodharLowerUnit_val, deodharLower, Units.val_mul, q']; rfl)
        have htail : IsLowerUni (deodharLowerUnit σ word steps q').val := by
          rw [deodharLowerUnit_val]
          exact isLowerUni_deodharLower h.2 q'
        change P σ * (rowLowerLift ν ψ (simpleLowerUnit (n := m + 1) i (q 0)) *
          rowDeodharLift ν ψ word steps q') =
          rowLowerLift ν ψ (deodharLowerUnit σ (i :: word) (.stay :: steps) q) *
            P (σ * deodharPerm (n := m + 1) word steps)
        change P σ * rowLowerLift ν ψ (simpleLowerUnit (n := m + 1) i (q 0)) =
          rowLowerLift ν ψ C * P σ at hmove
        rw [← mul_assoc, hmove, mul_assoc, ih h.2 q', ← mul_assoc,
          rowLowerLift_mul_unitri ν ψ hc htail, hL]
      | down =>
        let C : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ :=
          shearMatrixUnit (fun e => letterLeft_ne_letterRight (n := m + 1) i
            (σ.injective e)) (q 0)
        have hc : IsLowerUni C.val := isLowerUni_shear h.1 _
        have hB : InUpperBorel (rowOrderFactor 1 (simpleUpperUnit (n := m + 1) i (q 0))).val := by
          simpa [rowOrderFactor] using (simpleUpperUnit_upperUni (n := m + 1) i (q 0)).inUpperBorel
        have hC : permMatrixUnit K (m + 1) σ * simpleUpperUnit (n := m + 1) i (q 0) *
            (permMatrixUnit K (m + 1) σ)⁻¹ = C := shearMatrixUnit_conj_perm σ _ _
        have hmove := rowPermutationLift_mul_triangular ν ψ σ 1 Fin.revPerm hC hB
          (rowOrderFactor_rev_upperUni hc).inUpperBorel
        rw [rowTriangularLift_one] at hmove
        have hL : deodharLowerUnit σ (i :: word) (.down :: steps) q =
            C * deodharLowerUnit τ word steps q' := Units.ext (by
              simp only [deodharLowerUnit_val, deodharLower, Units.val_mul, τ, q']; rfl)
        have htail : IsLowerUni (deodharLowerUnit τ word steps q').val := by
          rw [deodharLowerUnit_val]
          exact isLowerUni_deodharLower h.2 q'
        change P σ * ((rowUpperLift ν ψ (simpleUpperUnit (n := m + 1) i (q 0)) *
          P (adjSwap (n := m + 1) i)) * rowDeodharLift ν ψ word steps q') =
          rowLowerLift ν ψ (deodharLowerUnit σ (i :: word) (.down :: steps) q) *
            P (σ * (adjSwap (n := m + 1) i * deodharPerm (n := m + 1) word steps))
        change P σ * rowUpperLift ν ψ (simpleUpperUnit (n := m + 1) i (q 0)) =
          rowLowerLift ν ψ C * P σ at hmove
        rw [← mul_assoc, ← mul_assoc, hmove, mul_assoc (rowLowerLift ν ψ C) (P σ),
          ← hP, mul_assoc, ih h.2 q', ← mul_assoc, rowLowerLift_mul_unitri ν ψ hc htail, hL,
          ← mul_assoc]

/-- At the identity initial permutation the chart lift is the lift of its lower form. -/
theorem rowDeodharLift_lower_one (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {word : List (Fin m)} {steps : List DeodharStep}
    (h : DeodharValid (1 : Equiv.Perm (Fin (m + 1))) word steps) (q : ℕ → K) :
    rowDeodharLift ν ψ word steps q =
      rowLowerLift ν ψ (deodharLowerUnit 1 word steps q) *
        rowPermutationLift ν ψ m (deodharPerm (n := m + 1) word steps) := by
  simpa using rowDeodharLift_lower ν ψ h q

end Counting
