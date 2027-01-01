module

public import SchubertCounting.Paper.CountingPerturbCyclicRot
public import SchubertCounting.Paper.CountingPerturbConjRich
public import SchubertCounting.Paper.CountingPerturbFactorMap
public import SchubertCounting.Paper.CountingGenericThirdChart

/-! # Rotating the valued target and its pair of flags -/

@[expose] public section

namespace Counting

open Matrix SeriesFields IterPuiseux BruhatIntervals.TypeA

variable {n : ℕ} {K : Type*} [Field K]

/-- Rotation keeps the diagonal of the target. -/
noncomputable def rotatedTarget (g U : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  rotTarget (Ring.inverse U) (diagonal fun i => g i i)

/-- The rotated flag representatives use the third and first original flags. -/
noncomputable def rotatedFlagPair (g U F : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K :=
  (permBlock Fin.revPerm * (Ring.inverse U * F),
    diagonal (fun i => (g i i)⁻¹) * (permBlock Fin.revPerm * F))

/-- The rotated target has exactly the transported costs of the rotation formula. -/
theorem rotatedTarget_valued {b : ℕ} {ω : LowerPos n → Fin b → ℚ}
    {g U τ V : Matrix (Fin n) (Fin n) (IterPuiseux b)}
    (hg : IsValuedTarget ω g) (hm : IsStrictMonge ω) (hFac : IsFactor g U τ V) :
    IsValuedTarget (rotPosVal ω) (rotatedTarget g U) := by
  have hU := hFac.1.ringInverse
  have hg' : Ring.inverse U * g = permBlock Fin.revPerm * (τ * V) := by
    rw [mul_eq_upperUni_mul_permBlock hFac.2.2.2]
    simp only [← Matrix.mul_assoc, hU.2.1, Matrix.one_mul]
  refine rotTarget_valued (D := diagonal fun i => g i i) hg hm hU.1 ?_
    (fun i j h => diagonal_apply_ne _ h) (fun j => diagonal_apply_eq _ j)
  intro r c hrc
  rw [hg', permBlock_mul_apply]
  change (τ * V) r.rev c = 0
  exact (hFac.2.1.inUpperBorel.mul hFac.2.2.1.inUpperBorel).1 _ _ (by
    rw [Fin.lt_def, Fin.val_rev]
    omega)

/-- The rotation of a solution pair belongs to the rotated Richardson incidence problem. -/
theorem isPairSolution_rotated {a a' z : Equiv.Perm (Fin n)}
    {g U τ V F G : Matrix (Fin n) (Fin n) K} (hD : ∀ i, g i i ≠ 0)
    (hFac : IsFactor g U τ V) (hSol : IsPairSolution a a' z g F G) :
    IsPairSolution a' (Fin.revPerm * z) (Fin.revPerm * a) (rotatedTarget g U)
      (rotatedFlagPair g U F).1 (rotatedFlagPair g U F).2 := by
  obtain ⟨hF, hG, b, hb, h⟩ := hSol
  obtain ⟨H, hH, hUH⟩ := inRichardson_thirdFlag hFac.1 hFac.2.1 hFac.2.2.1 hFac.2.2.2 hF.1 hG.1 hb h
  have hU := hFac.1.ringInverse.2.1
  have hH' : Ring.inverse U * F = H := by rw [← hUH, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hrF := inRichardson_rev_mul' hH
  rw [rev_mul_rev_mul] at hrF
  have hrG := inRichardson_diagonal_mul
    (fun i => isUnit_iff_ne_zero.mpr (inv_ne_zero (hD i))) (inRichardson_rev_mul' hF)
  refine ⟨by simpa only [rotatedFlagPair, hH'] using hrF, hrG, 1, inUpperBorel_one, ?_⟩
  simp only [rotatedTarget, rotatedFlagPair, hH', Matrix.mul_one]
  have hD' : diagonal (fun i => g i i) * diagonal (fun i => (g i i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hD i))
  simpa only [Matrix.mul_one, Matrix.mul_assoc] using
    (rot_pair hU (show F = U * H * 1 by simpa only [Matrix.mul_one] using hUH.symm) hD')

/-- Reversing the length equation gives the balanced triple after one rotation. -/
theorem length_balanced_rotated (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v) :
    (permutationCoxeterSystem n).length (Fin.revPerm * u) =
      (permutationCoxeterSystem n).length v +
          (permutationCoxeterSystem n).length (Fin.revPerm * w) := by
  have hu := length_rev_mul_add u
  have hw := length_rev_mul_add w
  omega

end Counting
