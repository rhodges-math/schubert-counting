module

public import SchubertCounting.Paper.CountingFixedJoinWitnessAffine
public import SchubertCounting.Paper.CountingJoinCongruenceCopies

/-! # The shared minimum minor for all right-witness blocks -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {D : Type} [DivisionRing D] {α : Type*} [Fintype α] [DecidableEq α]
  {s h r : ℕ}

private theorem mul_piScale {a c d : Type*} [Fintype c] (b : ℤ)
    (A : Matrix a c (Laur D)) (V : Matrix c d (Laur D)) :
    A * piScale b V = piScale b (A * V) := by
  refine Matrix.ext fun i j => ?_
  simp only [piScale, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← piPow_comm b (A i k), mul_assoc]

/-- A single minimum-order minor serves every target copy. Each block of the integral
right witness is the output of the bordered system with the corresponding selector. -/
theorem selectedRightWitness (b : ℕ) (e : Fin h) (v : Fin s → Laur D)
    (J : (Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur D))ˣ)
    (A : (Matrix (Fin s × α) (Fin s × α) (Laur D))ˣ)
    (I : Fin r → Fin s) (L : Fin r → Fin h) (H : (Matrix (Fin r) (Fin r) (Laur D))ˣ)
    (hH : H.val = (rightSlice e ((J⁻¹).val * repeatCol v)).submatrix I L)
    (hRank : rightRank (rightSlice e ((J⁻¹).val * repeatCol v)) = r)
    (hMin : ∀ (I' : Fin r → Fin s) (L' : Fin r → Fin h),
      detOrder H.val ≤ detOrder ((rightSlice e ((J⁻¹).val * repeatCol v)).submatrix I' L'))
    (hDom : ∀ a : α, columnOrderDominates (rightSlice e ((J⁻¹).val * repeatCol v))
      ((piScale b ((A⁻¹).val * repeatCol v)).submatrix (fun i => (i, a)) id)) :
    ∃ X : Matrix (Fin h × α) α (Laur D), IsIntMat X ∧
      copyDiag (rightSlice e ((J⁻¹).val * repeatCol v)) * X = piScale b ((A⁻¹).val * repeatCol v) ∧
      ∀ a : α, ∃ B : (Matrix (((Fin s × Fin h) ⊕ (Fin s × α)) ⊕ Fin r)
          (((Fin s × Fin h) ⊕ (Fin s × α)) ⊕ Fin r) (Laur D))ˣ,
        B.val = minorWitnessSquare J.val A.val
          (repeatCol v * (rowPick L).transpose) (rowPick (fun i => (I i, e)))
          (rowPick (fun i => (I i, a))) ∧
        X.submatrix (fun i => (i, a)) id =
          minorWitnessRead (rowPick L).transpose * (B⁻¹).val *
            minorWitnessCols (piScale b (repeatCol v)) := by
  let Q := rightSlice e ((J⁻¹).val * repeatCol v)
  let Z := piScale b ((A⁻¹).val * repeatCol v)
  let X₀ (a : α) : Matrix (Fin h) α (Laur D) :=
    (rowPick L).transpose * ((H⁻¹).val * (Z.submatrix (fun i => (i, a)) id).submatrix I id)
  have hX (a : α) : IsIntMat (X₀ a) ∧ Q * X₀ a = Z.submatrix (fun i => (i, a)) id :=
    minor_integral_witness Q (Z.submatrix (fun i => (i, a)) id) I L H hH hRank hMin (hDom a)
  let X : Matrix (Fin h × α) α (Laur D) := Matrix.of fun i j => X₀ i.2 i.1 j
  refine ⟨X, fun i j => (hX i.2).1 i.1 j, ?_, ?_⟩
  · refine Matrix.ext fun ⟨i, a⟩ j => ?_
    have he := congrArg (fun M : Matrix (Fin s) α (Laur D) => M i j) (hX a).2
    simpa [X, copyDiag, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul] using he
  · intro a
    let V : Matrix (Fin s × Fin h) (Fin r) (Laur D) := repeatCol v * (rowPick L).transpose
    let R : Matrix (Fin r) (Fin s × Fin h) (Laur D) := rowPick (fun i => (I i, e))
    let S : Matrix (Fin r) (Fin s × α) (Laur D) := rowPick (fun i => (I i, a))
    let W : Matrix (Fin s × α) α (Laur D) := piScale b (repeatCol v)
    have hH' : H.val = R * (J⁻¹).val * V := by
      change H.val = R * (J⁻¹).val * (repeatCol v * (rowPick L).transpose)
      rw [← Matrix.mul_assoc, Matrix.mul_assoc R, mul_rowPick_transpose, rowPick_mul]
      exact hH
    obtain ⟨B, hB⟩ := isUnit_minorWitnessSquare J A V R S H hH'
    refine ⟨B, hB, ?_⟩
    have hZ : S * ((A⁻¹).val * W) = (Z.submatrix (fun i => (i, a)) id).submatrix I id := by
      change rowPick (fun i => (I i, a)) * ((A⁻¹).val * piScale b (repeatCol v)) = _
      rw [mul_piScale, rowPick_mul]
      rfl
    change X₀ a = minorWitnessRead (rowPick L).transpose * (B⁻¹).val * minorWitnessCols W
    rw [minorWitnessSquare_readback J A V R S H hH' B hB, hZ]

end Counting.FixedJoin
