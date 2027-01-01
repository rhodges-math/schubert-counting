module

public import SchubertCounting.Paper.CountingTriangleLatticeGaussian

/-! # Reading the first two pivots in a prescribed row order -/

@[expose] public section

namespace Counting

open Matrix

variable {n m : ℕ} {D Γ V : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V]

private theorem gaussianClearRow_zero_pivot (B : Matrix (Fin n) (Fin n) D) (j : Fin n) :
    gaussianClearRow B 0 j = B.row j := by
  have hSpan : gaussianRowSpan B 0 = ⊥ := by simp [gaussianRowSpan]
  have h := (clearRow_spec (gaussianRowSpan B 0) (B.row j)).1
  rw [hSpan, Submodule.mem_bot] at h
  change clearRow (gaussianRowSpan B 0) (B.row j) = B.row j
  rw [hSpan]
  exact (sub_eq_zero.mp h).symm

private theorem reordered_pivot_entry {B : (Matrix (Fin n) (Fin n) D)ˣ}
    (ρ : Equiv.Perm (Fin n)) (i j : Fin n) :
    ((permMatrixUnit D n ρ)⁻¹ * B).val i j = B.val (ρ i) j := by
  rw [← map_inv]
  exact permBlock_mul_apply ρ⁻¹ B.val i j

private theorem divisionRingOrderedPivotValues_of_begins
    (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ) (ρ : Equiv.Perm (Fin (m + 1)))
    (j p : Fin (m + 1)) :
    let B := (permMatrixUnit D (m + 1) ρ)⁻¹ * A
    RowBegins (gaussianClearRow B.val j.val j) p →
      divisionRingOrderedPivotValues ν ψ A ρ (ρ j) =
        ψ (val0 ν (gaussianClearRow B.val j.val j p)) := by
  intro B h
  have hp := (gaussianPivotColumn_begins B.val B.isUnit j).unique h
  change ψ (val0 ν (gaussianClearRow B.val (ρ.symm (ρ j)).val (ρ.symm (ρ j))
    (gaussianPivotColumn B.val B.isUnit (ρ.symm (ρ j))))) = _
  rw [Equiv.symm_apply_apply, hp]

private theorem reordered_gaussian_first_begins
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ) (ρ : Equiv.Perm (Fin (m + 1)))
    (h0 : A.val (ρ 0) 0 ≠ 0) :
    let B := (permMatrixUnit D (m + 1) ρ)⁻¹ * A
    RowBegins (gaussianClearRow B.val (0 : ℕ) 0) 0 := by
  intro B
  refine ⟨?_, fun j hj => (not_lt_of_ge (Fin.zero_le j) hj).elim⟩
  rw [gaussianClearRow_zero_pivot]
  exact (reordered_pivot_entry ρ 0 0).trans_ne h0

/-- The first pivot is the leftmost entry of the first row when that entry is nonzero. -/
theorem divisionRingPivotValues_fst_of_ne_zero
    (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ) (ρ : Equiv.Perm (Fin (m + 1)))
    (h0 : A.val (ρ 0) 0 ≠ 0) :
    divisionRingOrderedPivotValues ν ψ A ρ (ρ 0) = ψ (val0 ν (A.val (ρ 0) 0)) := by
  rw [divisionRingOrderedPivotValues_of_begins ν ψ A ρ 0 0 (reordered_gaussian_first_begins A ρ h0)]
  let B := (permMatrixUnit D (m + 1) ρ)⁻¹ * A
  change ψ (val0 ν (gaussianClearRow B.val 0 0 0)) = _
  rw [gaussianClearRow_zero_pivot]
  exact congrArg (ψ ∘ val0 ν) (reordered_pivot_entry ρ 0 0)

/-- The first elimination step subtracts the multiplier on the left, retaining
the original ordering of factors over a division ring. -/
theorem reordered_gaussian_second_row_entry
    (A : (Matrix (Fin (m + 2)) (Fin (m + 2)) D)ˣ) (ρ : Equiv.Perm (Fin (m + 2)))
    (h0 : A.val (ρ 0) 0 ≠ 0) (j : Fin (m + 2)) (c : Fin (m + 2)) :
    let B := (permMatrixUnit D (m + 2) ρ)⁻¹ * A
    gaussianClearRow B.val 1 j c =
      A.val (ρ j) c - (A.val (ρ j) 0 * (A.val (ρ 0) 0)⁻¹) * A.val (ρ 0) c := by
  intro B
  have hC : gaussianPivotColumn B.val B.isUnit 0 = 0 :=
    (gaussianPivotColumn_begins B.val B.isUnit 0).unique (reordered_gaussian_first_begins A ρ h0)
  have h := gaussianClearRow_step B.val B.isUnit (0 : Fin (m + 2)) j
  dsimp only at h
  rw [hC] at h
  change gaussianClearRow B.val 1 j = gaussianClearRow B.val 0 j -
    (gaussianClearRow B.val 0 j 0 * (gaussianClearRow B.val 0 0 0)⁻¹) •
      gaussianClearRow B.val 0 0 at h
  rw [gaussianClearRow_zero_pivot, gaussianClearRow_zero_pivot] at h
  have hc := congrFun h c
  change gaussianClearRow B.val 1 j c = B.val j c - (B.val j 0 * (B.val 0 0)⁻¹) * B.val 0 c at hc
  rw [hc]
  have hEntry (i j : Fin (m + 2)) : B.val i j = A.val (ρ i) j := reordered_pivot_entry ρ i j
  simp only [hEntry]

/-- When the second column of the cleared second row is nonzero, it gives the
second pivot in the prescribed row order. -/
theorem divisionRingPivotValues_snd_of_ne_zero
    (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (A : (Matrix (Fin (m + 2)) (Fin (m + 2)) D)ˣ) (ρ : Equiv.Perm (Fin (m + 2)))
    (h0 : A.val (ρ 0) 0 ≠ 0)
    (h1 : A.val (ρ 1) 1 - (A.val (ρ 1) 0 * (A.val (ρ 0) 0)⁻¹) * A.val (ρ 0) 1 ≠ 0) :
    divisionRingOrderedPivotValues ν ψ A ρ (ρ 1) =
      ψ (val0 ν (A.val (ρ 1) 1 - (A.val (ρ 1) 0 * (A.val (ρ 0) 0)⁻¹) * A.val (ρ 0) 1)) := by
  let B := (permMatrixUnit D (m + 2) ρ)⁻¹ * A
  have hBegin : RowBegins (gaussianClearRow B.val 1 1) 1 := by
    refine ⟨?_, fun j hj => ?_⟩
    · rw [show gaussianClearRow B.val 1 1 1 = _ from reordered_gaussian_second_row_entry A ρ h0 1 1]
      exact h1
    · have he : j = 0 := by
        apply Fin.ext
        change j.val < 1 at hj
        change j.val = 0
        omega
      subst j
      rw [show gaussianClearRow B.val 1 1 0 = _ from reordered_gaussian_second_row_entry A ρ h0 1 0,
        mul_assoc, inv_mul_cancel₀ h0, mul_one, sub_self]
  rw [divisionRingOrderedPivotValues_of_begins ν ψ A ρ 1 1 hBegin]
  exact congrArg (ψ ∘ val0 ν) (reordered_gaussian_second_row_entry A ρ h0 1 1)

end Counting
