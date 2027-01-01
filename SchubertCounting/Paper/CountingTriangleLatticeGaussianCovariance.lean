module

public import SchubertCounting.Paper.CountingTriangleLatticeGaussian
public import SchubertCounting.Paper.CountingTriangleLatticeClearingPivot
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Triangular covariance of pivot values over a division ring -/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {D : Type*} [DivisionRing D]

/-- Upper triangular invertible matrices have nonzero diagonal entries over a
division ring. Multiplication on the right preserves the space of rows supported
on a final interval, and restricts to an automorphism of that finite-dimensional space. -/
theorem inUpperBorel_of_isUnit_upper_division
    {A : Matrix (Fin n) (Fin n) D} (hA : IsUnit A) (hUp : IsUpper A) :
    InUpperBorel A := by
  refine ⟨hUp, fun i => isUnit_iff_ne_zero.mpr ?_⟩
  obtain ⟨B, rfl⟩ := hA
  let S : Submodule D (Fin n → D) :=
    { carrier := {x | ∀ k, k < i → x k = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := by
        intro x y hx hy k hk
        change x k + y k = 0
        rw [hx k hk, hy k hk, add_zero]
      smul_mem' := by
        intro a x hx k hk
        change a * x k = 0
        rw [hx k hk, mul_zero] }
  let f : S →ₗ[D] S := (B.val.vecMulLinear.comp S.subtype).codRestrict S (fun x k hk => by
    change (x.val ᵥ* B.val) k = 0
    rw [Matrix.vecMul, dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j < i
    · rw [show x.val j = 0 from x.property j hj, zero_mul]
    · rw [hUp j k (hk.trans_le (le_of_not_gt hj)), mul_zero])
  have hInj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have he : x.val ᵥ* B.val = y.val ᵥ* B.val := congrArg Subtype.val h
    calc
      x.val = (x.val ᵥ* B.val) ᵥ* B.inv := by
        rw [Matrix.vecMul_vecMul, B.val_inv, Matrix.vecMul_one]
      _ = (y.val ᵥ* B.val) ᵥ* B.inv := congrArg (· ᵥ* B.inv) he
      _ = y.val := by rw [Matrix.vecMul_vecMul, B.val_inv, Matrix.vecMul_one]
  let e : S := ⟨Pi.single i 1, fun k hk => Pi.single_eq_of_ne hk.ne _⟩
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp hInj) e
  have hi : (x.val ᵥ* B.val) i = 1 := by
    have h := congrFun (congrArg Subtype.val hx) i
    change (x.val ᵥ* B.val) i = (Pi.single i (1 : D) : Fin n → D) i at h
    simpa only [Pi.single_eq_same] using h
  have hm : (x.val ᵥ* B.val) i = x.val i * B.val i i := by
    rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single i]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · rw [show x.val j = 0 from x.property j h, zero_mul]
      · rw [hUp j i h, mul_zero]
    · simp
  exact fun h => zero_ne_one (by simpa only [hm, h, mul_zero] using hi)

variable {m : ℕ} {Γ V : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ

private theorem reversed_row (A : Matrix (Fin (m + 1)) (Fin (m + 1)) D) (i : Fin (m + 1)) :
    (permBlock Fin.revPerm * A).row i = A.row i.rev := by
  funext j
  exact permBlock_mul_apply _ _ _ _

private theorem reversed_rowSpan (A : Matrix (Fin (m + 1)) (Fin (m + 1)) D) (i : Fin (m + 1)) :
    laterRowSpan (permBlock Fin.revPerm * A) i.rev = gaussianRowSpan A i.val := by
  unfold laterRowSpan gaussianRowSpan
  congr 1
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hr : j.rev < i := by simpa only [Fin.rev_rev] using Fin.rev_lt_rev.mpr hj
    exact ⟨j.rev, hr, (reversed_row A j).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.rev, by exact Fin.rev_lt_rev.mpr hj, by rw [reversed_row, Fin.rev_rev]⟩

/-- Top-to-bottom pivot values are the bottom-to-top values on the reversed matrix,
with the same original row labels. -/
theorem divisionRingOrderedPivotValues_eq_bottom (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (A : U) (π : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    divisionRingOrderedPivotValues ν ψ A π i =
      ψ (bottomPivotValue ν
        (permBlock Fin.revPerm * ((permMatrixUnit D (m + 1) π)⁻¹ * A).val) (π.symm i).rev) := by
  let B := (permMatrixUnit D (m + 1) π)⁻¹ * A
  let j := π.symm i
  change ψ (val0 ν (gaussianClearRow B.val j.val j (gaussianPivotColumn B.val B.isUnit j))) =
    ψ (bottomPivotValue ν (permBlock Fin.revPerm * B.val) j.rev)
  rw [bottomPivotValue, rowPivotValue, reversed_rowSpan, reversed_row, Fin.rev_rev]
  exact congrArg ψ (leadingRowValue_of_begins ν (gaussianPivotColumn_begins B.val B.isUnit j)).symm

/-- At the identity order, the ordered pivot values are the images of the bottom pivot values of the
row-reversed matrix, read in reverse. -/
theorem divisionRingOrderedPivotValues_one (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (A : U) (i : Fin (m + 1)) :
    divisionRingOrderedPivotValues ν ψ A 1 i =
      ψ (bottomPivotValue ν (permBlock Fin.revPerm * A.val) i.rev) := by
  have h := divisionRingOrderedPivotValues_eq_bottom ν ψ A 1 i
  change divisionRingOrderedPivotValues ν ψ A 1 i =
    ψ (bottomPivotValue ν (permBlock Fin.revPerm * ((permMatrixUnit D (m + 1) 1)⁻¹ * A).val)
      i.rev) at h
  simpa only [map_one, inv_one, one_mul] using h

/-- At the reversed order, the ordered pivot values are the images of the bottom pivot values. -/
theorem divisionRingOrderedPivotValues_rev (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (A : U) (i : Fin (m + 1)) :
    divisionRingOrderedPivotValues ν ψ A Fin.revPerm i = ψ (bottomPivotValue ν A.val i) := by
  let R := permMatrixUnit D (m + 1) Fin.revPerm
  rw [divisionRingOrderedPivotValues_eq_bottom]
  change ψ (bottomPivotValue ν (R.val * (R⁻¹ * A).val) i.rev.rev) = _
  rw [← Units.val_mul, ← mul_assoc, mul_inv_cancel, one_mul, Fin.rev_rev]

/-- Upper triangular multiplication adds the reverse-order pivot values. -/
theorem divisionRingPivotValues_rev_mul_upper (ν : AddValuation D (WithTop Γ))
    (ψ : Γ →+ V) {A B : U} (hB : IsUpper B.val) :
    divisionRingOrderedPivotValues ν ψ (B * A) Fin.revPerm =
      divisionRingOrderedPivotValues ν ψ B Fin.revPerm +
        divisionRingOrderedPivotValues ν ψ A Fin.revPerm := by
  have hBu := inUpperBorel_of_isUnit_upper_division B.isUnit hB
  funext i
  simp only [Pi.add_apply, divisionRingOrderedPivotValues_rev, Units.val_mul]
  have h := bottomPivotValue_perm_upper ν (1 : Equiv.Perm (Fin (m + 1))) hBu i
  have hDiag : bottomPivotValue ν B.val i = val0 ν (B.val i i) := by
    change bottomPivotValue ν (permBlock 1 * B.val) i = val0 ν (B.val i i) at h
    simpa only [permBlock_one, Matrix.one_mul] using h
  rw [bottomPivotValue_mul_upper ν A.isUnit hBu, hDiag, map_add, add_comm]

/-- Lower triangular multiplication adds the identity-order pivot values. -/
theorem divisionRingOrderedPivotValues_mul_lower (ν : AddValuation D (WithTop Γ))
    (ψ : Γ →+ V) {A L : U} (hL : ∀ i j, i < j → L.val i j = 0) :
    divisionRingOrderedPivotValues ν ψ (L * A) 1 =
      divisionRingOrderedPivotValues ν ψ L 1 + divisionRingOrderedPivotValues ν ψ A 1 := by
  let R := permMatrixUnit D (m + 1) Fin.revPerm
  have hR : R⁻¹ = R := inv_eq_of_mul_eq_one_right (Units.ext permBlock_rev_mul_self)
  let B := R * L * R⁻¹
  have hEntry (i j : Fin (m + 1)) : B.val i j = L.val i.rev j.rev := by
    change (R * L * R⁻¹).val i j = _
    rw [hR]
    exact permBlock_mul_mul_permBlock_apply Fin.revPerm Fin.revPerm L.val i j
  have hB : InUpperBorel B.val := inUpperBorel_of_isUnit_upper_division B.isUnit fun i j hj => by
    rw [hEntry]
    exact hL _ _ (Fin.rev_lt_rev.mpr hj)
  have hPermZero (j : Fin (m + 1)) : bottomPivotValue ν R.val j = 0 := by
    have h := bottomPivotValue_perm_upper ν Fin.revPerm
      (inUpperBorel_one (n := m + 1) (Q := D)) j
    change bottomPivotValue ν (permBlock Fin.revPerm) j = 0
    simpa [val0_one] using h
  have hMain : (R * (L * A)).val = (B * (R * A)).val := by
    apply congrArg (fun X : U => X.val)
    dsimp only [B]
    group
  have hLeft : (R * L).val = (B * R).val := by
    apply congrArg (fun X : U => X.val)
    dsimp only [B]
    group
  funext i
  simp only [Pi.add_apply, divisionRingOrderedPivotValues_one]
  change ψ (bottomPivotValue ν (R * (L * A)).val i.rev) =
    ψ (bottomPivotValue ν (R * L).val i.rev) + ψ (bottomPivotValue ν (R * A).val i.rev)
  rw [hMain, hLeft, Units.val_mul B, Units.val_mul B,
    bottomPivotValue_mul_upper ν (R * A).isUnit hB,
    bottomPivotValue_mul_upper ν R.isUnit hB, hPermZero, zero_add, map_add, add_comm]

/-- Row permutation covariance, with the values recorded in the original labels. -/
theorem divisionRingOrderedPivotValues_perm_left (ν : AddValuation D (WithTop Γ))
    (ψ : Γ →+ V) (A : U) (π σ : Equiv.Perm (Fin (m + 1))) :
    divisionRingOrderedPivotValues ν ψ ((permMatrixUnit D (m + 1) π)⁻¹ * A) σ =
      divisionRingOrderedPivotValues ν ψ A (π * σ) ∘ π := by
  let P := permMatrixUnit D (m + 1)
  have hFactor : (P σ)⁻¹ * ((P π)⁻¹ * A) = (P (π * σ))⁻¹ * A := by
    rw [map_mul, _root_.mul_inv_rev, mul_assoc]
  funext i
  simp only [Function.comp_apply, divisionRingOrderedPivotValues_eq_bottom]
  change ψ (bottomPivotValue ν (permBlock Fin.revPerm * ((P σ)⁻¹ * ((P π)⁻¹ * A)).val)
      (σ.symm i).rev) =
    ψ (bottomPivotValue ν (permBlock Fin.revPerm * ((P (π * σ))⁻¹ * A).val)
      ((π * σ).symm (π i)).rev)
  rw [hFactor]
  have hi : (π * σ).symm (π i) = σ.symm i := by
    change σ.symm (π.symm (π i)) = σ.symm i
    rw [Equiv.symm_apply_apply]
  rw [hi]

/-- Right upper unitriangular multiplication preserves pivots in every row order. -/
theorem divisionRingPivotValues_mul_upperUni (ν : AddValuation D (WithTop Γ))
    (ψ : Γ →+ V) {A B : U} (π : Equiv.Perm (Fin (m + 1))) (hB : IsUpperUni B.val) :
    divisionRingOrderedPivotValues ν ψ (A * B) π = divisionRingOrderedPivotValues ν ψ A π := by
  let P := permMatrixUnit D (m + 1)
  obtain ⟨F, _⟩ := exists_lowerBruhatForm_gaussian ((P π)⁻¹ * A)
  let G : LowerBruhatForm ((P π)⁻¹ * (A * B)) :=
    ⟨F.lower, F.perm, F.upper * B, F.lowerUni, F.upperBorel.mul hB.inUpperBorel,
      by simpa only [mul_assoc] using congrArg (· * B) F.factor_eq⟩
  rw [divisionRingOrderedPivotValues_eq ν ψ _ _ G, divisionRingOrderedPivotValues_eq ν ψ _ _ F]
  funext i
  simp only [Function.comp_apply, G, LowerBruhatForm.pivotValues, Units.val_mul,
    IsUpper.mul_apply_self F.upperBorel.1 hB.1, hB.2, mul_one]

end Counting
