module

public import SchubertCounting.Paper.CountingFixedJoinProductXOrder
public import SchubertCounting.Paper.CountingFixedJoinProductXPassive
public import SchubertCounting.Paper.CountingFixedJoinWitnessFullness

/-! # Base fullness agrees with the intrinsic active-over-passive square -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E D S ι κ : Type} [Field E] [DivisionRing D] [Field S] [Algebra E D]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ]
  {s hX hY h active bound fixed : ℕ}

/-- The base product square is full exactly when the active generic square is full
over the passive division-ring model. The statement applies to bordered pencils too. -/
theorem productBase_isUnit_iff_active
    (ρ : D →+* Matrix (Fin h) (Fin h) S) (ψ : E →+* S)
    (hφ : ∀ a, ρ ((algebraMap E D) a) = Matrix.scalar (Fin h) (ψ a))
    (Y : κ → D) (hh : 0 < h)
    (hPassive : PreservesFullness ψ (optLetter fun l => ρ (Y l)) bound)
    (hPassSize : hX * s ≤ bound)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY)
    (hActive : PreservesFullness (RingHom.id D)
        (fun l => (optLetter TX l).map (algebraMap E D)) active)
    (hActiveSize : s ≤ active)
    (hFixed : PreservesFullness (RingHom.id E) (optLetter TY) fixed) (hFixedSize : hX * s ≤ fixed) :
    IsUnit (productLaurPencil C TX TY eX eY (.base, .base)) ↔
      IsUnit (letterPencilLaur (activeXCoeffs C Y)) := by
  let C₀ := passiveXCoeffs C (optLetter TX)
  let e := Equiv.prodAssoc (Fin s) (Fin hX) (Fin hY)
  let P := productLaurPencil C TX TY eX eY (.base, .base)
  have hEval : P.submatrix e e = letterTensorLaur (RingHom.id E) C₀ (optLetter TY) :=
    letterTensorLaur_passiveXCoeffs C TX TY eX eY .base .base
  have hsz : Fintype.card (Fin s × Fin hX) = hX * s := by simp [Nat.mul_comm]
  have hSplit := passiveSplit_evaluation_isUnit_iff ρ (algebraMap E D) ψ hφ Y hh hPassive
    (fun _ _ _ _ => mul_comm _ _) (hsz ▸ hPassSize) C₀
  have hCompare := congrArg IsUnit (evalDivisionPencil_passiveXCoeffs C (optLetter TX) rfl Y)
  constructor
  · intro hP
    have h₁ := hP.map (Matrix.reindexRingEquiv (Laur E) e.symm)
    change IsUnit (P.submatrix e e) at h₁
    rw [hEval] at h₁
    have hg := letterPencilLaur_isUnit_of_tensor (RingHom.id E) (optLetter TY)
      (Nat.zero_lt_of_lt eY.isLt) (fun _ _ _ _ => mul_comm _ _) C₀ h₁
    exact activeBase_generic_isUnit TX eX (activeXCoeffs C Y) (hCompare.mp (hSplit.mpr hg))
  · intro hG
    have h₁ := activeJoin_isUnit_of_generic TX eX .base hActive hActiveSize (activeXCoeffs C Y) hG
    have hg := hSplit.mp (hCompare.mpr h₁)
    have h₂ := isUnit_letterTensorLaur_of_fullness (RingHom.id E) (optLetter TY)
      (fun _ _ _ _ => mul_comm _ _) hFixed (hsz ▸ hFixedSize) C₀ hg
    rw [← hEval] at h₂
    have h₃ := h₂.map (Matrix.reindexRingEquiv (Laur E) e)
    change IsUnit ((P.submatrix e e).submatrix e.symm e.symm) at h₃
    have he : (P.submatrix e e).submatrix e.symm e.symm = P := by
      refine Matrix.ext fun i j => ?_
      change P (e (e.symm i)) (e (e.symm j)) = P i j
      simp only [Equiv.apply_symm_apply]
    rwa [he] at h₃

end Counting.FixedJoin
