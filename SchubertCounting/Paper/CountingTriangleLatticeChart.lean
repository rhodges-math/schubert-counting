module

public import SchubertCounting.Paper.CountingTriangleLatticeOmission
public import SchubertCounting.Paper.CountingValuedChartUnique

/-! # The exchange tensor of a given distinguished flag chart -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {K Γ V : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

private noncomputable def upperBorelUnit
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hB : InUpperBorel B) : U :=
  ⟨B, hB.exists_inv.choose, hB.exists_inv.choose_spec.2.2, hB.exists_inv.choose_spec.2.1⟩

omit [Module ℚ V] in
/-- Moving the tail diagonal through the pivot permutation gives a right upper
unitriangular tail. -/
theorem upperOrbit_unitriangular_tail {X : U} {τ : Equiv.Perm (Fin (m + 1))}
    (hX : InUpperOrbit τ X.val) :
    ∃ A N : U, InUpperBorel A.val ∧ IsUpperUni N.val ∧
      X = A * permMatrixUnit K (m + 1) τ * N := by
  obtain ⟨A, B, hA, hB, h⟩ := hX
  let Au := upperBorelUnit A hA
  let Bu := upperBorelUnit B hB
  let P := permMatrixUnit K (m + 1) τ
  let d := fun i => B i i
  have hd (i) : d i ≠ 0 := (hB.2 i).ne_zero
  let D := upperDiagonalUnit d hd
  have hD : IsDiagUnit D.val := by
    refine ⟨fun _ _ h => diagonal_apply_ne _ h, fun i => ?_⟩
    change IsUnit (diagonal d i i)
    rw [diagonal_apply_eq]
    exact (hd i).isUnit
  let E := P * D * P⁻¹
  have hE := isDiagUnit_perm_conj τ hD
  let N := D⁻¹ * Bu
  have hN : IsUpperUni N.val := by
    change IsUpperUni (diagonal (fun i => (d i)⁻¹) * B)
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [Matrix.diagonal_mul, hB.1 i j hij, mul_zero]
    · rw [Matrix.diagonal_mul, inv_mul_cancel₀ (hd i)]
  have he : X = Au * P * Bu := Units.ext h
  refine ⟨Au * E, N, hA.mul hE.inUpperBorel, hN, ?_⟩
  rw [he]
  change Au * P * Bu = (Au * (P * D * P⁻¹)) * P * (D⁻¹ * Bu)
  group

omit [Module ℚ V] in
/-- Moving the left factor's diagonal to the tail yields a left upper unitriangular
representative of the flag. -/
theorem upperOrbit_unitriangular_left {X : U} {τ : Equiv.Perm (Fin (m + 1))}
    (hX : InUpperOrbit τ X.val) :
    ∃ U₀ C : U, IsUpperUni U₀.val ∧ InUpperBorel C.val ∧
      X = U₀ * permMatrixUnit K (m + 1) τ * C := by
  obtain ⟨A, B, hA, hB, h⟩ := hX
  let Au := upperBorelUnit A hA
  let Bu := upperBorelUnit B hB
  let P := permMatrixUnit K (m + 1) τ
  let d := fun i => A i i
  have hd (i) : d i ≠ 0 := (hA.2 i).ne_zero
  let D := upperDiagonalUnit d hd
  have hD : IsDiagUnit D.val := by
    refine ⟨fun _ _ h => diagonal_apply_ne _ h, fun i => ?_⟩
    change IsUnit (diagonal d i i)
    rw [diagonal_apply_eq]
    exact (hd i).isUnit
  let E := P⁻¹ * D * P
  have hE : IsDiagUnit E.val := isDiagUnit_rowOrderFactor τ hD
  let A₀ := Au * D⁻¹
  have hA₀ : IsUpperUni A₀.val := by
    change IsUpperUni (A * diagonal (fun i => (d i)⁻¹))
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [Matrix.mul_diagonal, hA.1 i j hij, zero_mul]
    · rw [Matrix.mul_diagonal, mul_inv_cancel₀ (hd i)]
  have he : X = Au * P * Bu := Units.ext h
  refine ⟨A₀, E * Bu, hA₀, hE.inUpperBorel.mul hB, ?_⟩
  rw [he]
  change Au * P * Bu = (Au * D⁻¹) * P * ((P⁻¹ * D * P) * Bu)
  group

omit [Field K] [Module ℚ V] in
/-- The omitted coefficients depend only on the consumed initial segment. -/
theorem omissionCoeffs_congr_of_count (steps : List DeodharStep) (q q' : ℕ → K)
    (h : ∀ j < deodharCount steps, q j = q' j) :
    omissionCoeffs steps q = omissionCoeffs steps q' := by
  induction steps generalizing q q' with
  | nil => rfl
  | cons s steps ih =>
    cases s with
    | up => exact ih q q' h
    | stay =>
        apply congrArg₂ List.cons
        · exact h 0 (by simp [deodharCount])
        · apply ih
          intro j hj
          exact h (j + 1) (by simp [deodharCount] at hj ⊢; omega)
    | down =>
        apply ih
        intro j hj
        exact h (j + 1) (by simp [deodharCount] at hj ⊢; omega)

/-- For any representative of a given distinguished flag, the intrinsic exchange tensor
is the negative pairing of that chart's two increment lists. -/
theorem DeodharPath.exists_omission_tensor_of_repr (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {τ γ : Equiv.Perm (Fin (m + 1))} (p : DeodharPath K τ γ) {X C : U}
    (hC : InUpperBorel C.val) (hX : X.val = p.repr * C.val) :
    ∃ η, PivotTrace (orderedPivotValues ν ψ X Fin.revPerm) (matrixPivotValues ν ψ X)
      (chartOmissionValues ν ψ p.steps p.coeff) η ∧ matrixExchangeTensor ν ψ X =
        -(List.zipWith (fun u v => u ⊗ₜ[ℚ] v) (chartOmissionValues ν ψ p.steps p.coeff) η).sum := by
  have hUp : InUpperOrbit τ X.val := hX.symm ▸ (p.inRichardson.1.mul_upper hC)
  obtain ⟨A, N, hA, hN, hx⟩ := upperOrbit_unitriangular_tail hUp
  let Y := A * permMatrixUnit K (m + 1) τ
  have hy : X = Y * N := hx
  obtain ⟨s, q, B, η, hs, hv, hn, hB, hprod, htrace, hT⟩ :=
    exists_omission_tensor ν ψ hA (insertionWord τ)
  rw [wordPerm_insertionWord] at hprod htrace hT
  change Y.val = _ at hprod
  let D := B * N * C⁻¹
  have hD : InUpperBorel D.val := (hB.mul hN.inUpperBorel).mul hC.unit_inv_mem
  have he : deodharProd (insertionWord τ) s q * D.val = p.repr := calc
    _ = (Y * N).val * C.inv := by
      change deodharProd (insertionWord τ) s q * (B.val * N.val * C.inv) =
        (Y.val * N.val) * C.inv
      rw [hprod]
      simp only [Matrix.mul_assoc]
    _ = X.val * C.inv := by rw [← hy]
    _ = _ := by rw [hX, Matrix.mul_assoc, C.val_inv, Matrix.mul_one]
  obtain ⟨heq, hq⟩ := deodharProd_path_unique (insertionWord τ)
    (leftAscents_of_isReduced (isReduced_insertionWord τ)) 1
    hs p.steps_length hv p.valid hn p.staysNe hD he
  have hvals : chartOmissionValues ν ψ s q = chartOmissionValues ν ψ p.steps p.coeff := by
    unfold chartOmissionValues
    congr 1
    rw [← heq]
    exact omissionCoeffs_congr_of_count s q p.coeff hq
  rw [hvals] at htrace hT
  refine ⟨η, ?_, ?_⟩
  · rw [hy, matrixPivotValues_mul_upperUni ν ψ hN]
    have hv : orderedPivotValues ν ψ (Y * N) Fin.revPerm =
        orderedPivotValues ν ψ Y Fin.revPerm := by
      unfold orderedPivotValues
      rw [← mul_assoc, matrixPivotValues_mul_upperUni ν ψ hN]
    rw [hv]
    exact htrace
  · rw [hy, matrixExchangeTensor_mul_upperUni ν ψ hN]
    exact hT

end Counting
