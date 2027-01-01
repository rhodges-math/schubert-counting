module

public import SchubertCounting.Paper.CountingLetterRankLaurent
public import SchubertCounting.Paper.CountingLetterRankTensor

/-! # Laurent pencils under central substitutions

The substitution matrices have constant Laurent entries. Evaluating an integral
coefficient family gives an integral matrix, and reduction commutes with this
evaluation.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields

noncomputable section

variable {E S F : Type*} [DivisionRing E] [DivisionRing S] [Fintype F] {h : ℕ}

/-- Evaluate at central matrix entries that are constant in the outer Laurent variable. -/
def letterTensorLaur {m n : Type*} (φ : E →+* S) (C : F → Matrix m n (Laur E))
    (Y : F → Matrix (Fin h) (Fin h) S) : Matrix (m × Fin h) (n × Fin h) (Laur S) :=
  divisionPencilTensor (mapL φ) C (fun i => (Y i).map MNSeries.C)

private theorem commute_C_mapL (φ : E →+* S) (x : S) (hx : ∀ e, Commute x (φ e)) (f : Laur E) :
    Commute (MNSeries.C x : Laur S) (mapL φ f) := by
  apply laur_ext
  intro i
  rw [coeffL_C_mul, coeffL_mul_C, coeffL_mapL]
  exact (hx (coeffL f i)).eq

/-- A coefficient base change tensors with the identity when specialized. -/
theorem letterTensorLaur_change {s : ℕ} (φ : E →+* S)
    (C : F → Matrix (Fin s) (Fin s) (Laur E)) (Y : F → Matrix (Fin h) (Fin h) S)
    (hY : ∀ f p q c, Commute (Y f p q) (φ c)) (P Q : Matrix (Fin s) (Fin s) (Laur E)) :
    letterTensorLaur φ (fun i => P * C i * Q) Y =
      kronId (P.map (mapL φ)) * letterTensorLaur φ C Y * kronId (Q.map (mapL φ)) :=
  divisionPencilTensor_change _ C _ (fun f p q c => commute_C_mapL φ _ (hY f p q) c) P Q

/-- A constant tensor substitution preserves integrality. -/
theorem isIntMat_letterTensorLaur {m n : Type*} (φ : E →+* S) (C : F → Matrix m n (Laur E))
    (Y : F → Matrix (Fin h) (Fin h) S) (hC : ∀ i, IsIntMat (C i)) :
    IsIntMat (letterTensorLaur φ C Y) :=
  fun p q => isIntL_sum Finset.univ fun f _ =>
    isIntL_mul (isIntL_mapL (hC f p.1 q.1)) (isIntL_C _)

/-- A constant tensor substitution commutes with reduction of integral coefficients. -/
theorem redMat_letterTensorLaur {m n : Type*} (φ : E →+* S) (C : F → Matrix m n (Laur E))
    (Y : F → Matrix (Fin h) (Fin h) S) (hC : ∀ i, IsIntMat (C i)) :
    redMat (letterTensorLaur φ C Y) = divisionPencilTensor φ (fun i => redMat (C i)) Y := by
  refine Matrix.ext fun p q => ?_
  simp only [letterTensorLaur, divisionPencilTensor, redMat, Matrix.map_apply, redL_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [redL_mul (isIntL_mapL (hC f p.1 q.1)) (isIntL_C _), redL_mapL, redL_C]

end

end Counting
