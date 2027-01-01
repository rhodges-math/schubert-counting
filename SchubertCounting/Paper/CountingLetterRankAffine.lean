module

public import SchubertCounting.Paper.CountingLetterRankShift
public import SchubertCounting.Paper.CountingRankEvalRank
public import SchubertCounting.Paper.CountingRankSecondMain
public import SchubertCounting.Paper.CountingRankIncreaseCycle

/-! # Affine specialization in the last group

After a scalar shift makes the constant-letter matrix invertible, right scaling
of the tensor factor sets that matrix to the identity while preserving fullness.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields

noncomputable section

variable {k K ι : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {r s h : ℕ}

private theorem cMat_mul_cMat (A B : Matrix (Fin h) (Fin h) K) :
    cMat r (Fin s) A * cMat r (Fin s) B = cMat r (Fin s) (A * B) := by
  apply Matrix.ext
  intro p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · by_cases hpq : p.1 = q.1
    · simp [cMat, hpq, Matrix.mul_apply, map_sum, map_mul]
    · simp [cMat, hpq]
  · intro i _ hi
    simp [cMat, Ne.symm hi]
  · simp

private theorem cMat_one : cMat r (Fin s) (1 : Matrix (Fin h) (Fin h) K) = 1 := by
  apply Matrix.ext
  intro p q
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
    simp [cMat, Matrix.one_apply, Prod.ext_iff, h1, h2]

private theorem cMat_isUnit (A : Matrix (Fin h) (Fin h) K) (hA : IsUnit A) :
    IsUnit (cMat r (Fin s) A) := by
  obtain ⟨u, rfl⟩ := hA
  refine ⟨⟨_, cMat r (Fin s) ↑(u⁻¹ : (Matrix (Fin h) (Fin h) K)ˣ), ?_, ?_⟩, rfl⟩
  · change cMat r (Fin s) (u : Matrix (Fin h) (Fin h) K) *
      cMat r (Fin s) ↑(u⁻¹ : (Matrix (Fin h) (Fin h) K)ˣ) = 1
    rw [cMat_mul_cMat, Units.mul_inv, cMat_one]
  · change cMat r (Fin s) ↑(u⁻¹ : (Matrix (Fin h) (Fin h) K)ˣ) *
      cMat r (Fin s) (u : Matrix (Fin h) (Fin h) K) = 1
    rw [cMat_mul_cMat, Units.inv_mul, cMat_one]

private theorem secondMat_rescale (C : Option ι → Matrix (Fin s) (Fin s) (SkewD k r))
    (Y : Option ι → Matrix (Fin h) (Fin h) K) (W : Matrix (Fin h) (Fin h) K) :
    secondMat K C (fun i => Y i * W) = secondMat K C Y * cMat r (Fin s) W := by
  rw [secondMat_eq, secondMat_eq, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_assoc, cMat_mul_cMat]

/-- Inverting the constant-letter block gives a full affine evaluation. -/
theorem isUnit_secondMat_dehom (C : Option ι → Matrix (Fin s) (Fin s) (SkewD k r))
    (Y : Option ι → Matrix (Fin h) (Fin h) K) (hC : IsUnit (secondMat K C Y))
    (hY : IsUnit (Y none)) :
    IsUnit (secondMat K C (optLetter (fun i => Y (some i) * (Y none)⁻¹))) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hY
  have hEq : optLetter (fun i => Y (some i) * (Y none)⁻¹) =
      fun i => Y i * (Y none)⁻¹ := by
    funext i
    cases i with
    | none => exact (Matrix.mul_nonsing_inv _ hdet).symm
    | some i => rfl
  rw [hEq, secondMat_rescale]
  have hInv : IsUnit ((Y none)⁻¹) :=
    ⟨⟨_, _, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet⟩, rfl⟩
  exact hC.mul (cMat_isUnit _ hInv)

/-- A full homogeneous tuple can be shifted and rescaled to a full affine tuple. -/
theorem exists_secondMat_affine (C : Option ι → Matrix (Fin s) (Fin s) (SkewD k r))
    (Y : Option ι → Matrix (Fin h) (Fin h) K) (hC : IsUnit (secondMat K C Y))
    (T : Finset K) (hT : s * h + h < T.card) :
    ∃ Z : ι → Matrix (Fin h) (Fin h) K, IsUnit (secondMat K C (optLetter Z)) := by
  let Y₁ : Option ι → Matrix (Fin h) (Fin h) K := fun i => i.elim 1 (fun _ => 0)
  have htrial : Fintype.card (Fin s × Fin h) + h < T.card := by simpa using hT
  obtain ⟨a, _, hC', hY'⟩ := exists_full_affine_shift (secondMat K C Y)
    (secondMat K C Y₁) hC (Y none) T htrial
  let Y' := fun i => Y i + a • Y₁ i
  have hMil : secondMat K C Y' = secondMat K C Y + a • secondMat K C Y₁ := by
    simp only [Y', secondMat_eq_tensMat, tensMat_add_smul]
  have hf : IsUnit (secondMat K C Y') := by rwa [hMil]
  have hy : IsUnit (Y' none) := hY'
  exact ⟨_, isUnit_secondMat_dehom C Y' hf hy⟩

end

end Counting
