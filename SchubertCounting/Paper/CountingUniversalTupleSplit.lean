module

public import SchubertCounting.Paper.CountingTensorPencilRepeat
public import SchubertCounting.Paper.CountingFixedJoinSplitOrder
public import SchubertCounting.Paper.CountingRankEvalDomainGeneric

/-! # Fullness at every repeated ordinary generic size -/

@[expose] public section

namespace Counting

open Matrix SkewFields
open scoped Kronecker

variable {F m : Type*} [Field F] [Fintype m] [DecidableEq m] {h l : ℕ}

private theorem foldedRepeat_constant_entry (Y : Fin l → Matrix (Fin h) (Fin h) F)
    (u : ℕ) (f : Option (Fin l)) (p q : Fin h × Fin u) :
    optLetter (fun i => tensorRepeat u (Y i)) f (finProdFinEquiv p) (finProdFinEquiv q) =
      if p.2 = q.2 then optLetter Y f p.1 q.1 else 0 := by
  cases f with
  | none =>
    by_cases he : p.2 = q.2
    · simp [optLetter, Matrix.one_apply, Prod.ext_iff, he]
    · simp [optLetter, Prod.ext_iff, he]
  | some f =>
    let e : Fin h × Fin u ≃ Fin (h * u) := finProdFinEquiv
    change ((Y f) ⊗ₖ (1 : Matrix (Fin u) (Fin u) F)) (e.symm (e p)) (e.symm (e q)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    by_cases he : p.2 = q.2 <;> simp [kroneckerMap_apply, optLetter, Matrix.one_apply, he]

/-- Repetition produces a direct sum of the same full tensor square. -/
theorem foldedOrdinary_repeat (C : Option (Fin l) → Matrix m m F)
    (Y : Fin l → Matrix (Fin h) (Fin h) F) (u : ℕ)
    (hY : IsUnit (divisionPencilTensor (RingHom.id F) C (optLetter Y))) :
    IsUnit (divisionPencilTensor (RingHom.id F) C (optLetter (fun i => tensorRepeat u (Y i)))) := by
  let e : ((m × Fin h) × Fin u) ≃ m × Fin (h * u) :=
    (Equiv.prodAssoc m (Fin h) (Fin u)).trans ((Equiv.refl m).prodCongr finProdFinEquiv)
  let B := divisionPencilTensor (RingHom.id F) C (optLetter (fun i => tensorRepeat u (Y i)))
  have he : B.submatrix e e = rankKronR (divisionPencilTensor (RingHom.id F) C (optLetter Y)) := by
    refine Matrix.ext fun ⟨⟨p, i⟩, v⟩ ⟨⟨q, j⟩, w⟩ => ?_
    change (∑ f, C f p q * optLetter (fun k => tensorRepeat u (Y k)) f
      (finProdFinEquiv (i, v)) (finProdFinEquiv (j, w))) = _
    simp only [foldedRepeat_constant_entry, rankKronR, divisionPencilTensor, RingHom.id_apply]
    by_cases hv : v = w <;> simp [hv]
  have hu : IsUnit (rankKronR (h := u) (divisionPencilTensor (RingHom.id F) C (optLetter Y))) :=
    (isUnit_iff_rightNullity_eq_zero _).mpr
      (rightNullity_kronR ((isUnit_iff_rightNullity_eq_zero _).mp hY))
  have hu' : IsUnit ((Matrix.reindexRingEquiv F e.symm)
      (divisionPencilTensor (RingHom.id F) C (optLetter (fun i => tensorRepeat u (Y i))))) := by
    change IsUnit (B.submatrix e e)
    rw [he]
    exact hu
  exact (MulEquiv.isUnit_map (Matrix.reindexRingEquiv F e.symm)).mp hu'

omit [Fintype m] [DecidableEq m] in
private theorem foldedOrdinary_tensor (C : Option (Fin l) → Matrix m m F)
    (Y : Fin l → Matrix (Fin h) (Fin h) F) :
    flatMat (evalPencilR C Y) = divisionPencilTensor (RingHom.id F) C (optLetter Y) := by
  refine Matrix.ext fun ⟨p, i⟩ ⟨q, j⟩ => ?_
  simp [flatMat, evalPencilR, divisionPencilTensor, Matrix.algebraMap_eq_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply, Matrix.sum_apply, Matrix.diagonal_mul,
    Fintype.sum_option, optLetter]

/-- A full ordinary tensor specialization gives a full generic matrix at every multiple
of its size, by repetition and polynomial determinant specialization. -/
theorem foldedOrdinary_generic_multiples (C : Option (Fin l) → Matrix m m F)
    (Y : Fin l → Matrix (Fin h) (Fin h) F) (u : ℕ)
    (hY : IsUnit (divisionPencilTensor (RingHom.id F) C (optLetter Y))) :
    IsUnit (flatMat (evalPencilR C (genMatrix F l (h * u)))) := by
  refine isUnit_flat_generic C (fun i => tensorRepeat u (Y i)) ?_
  rw [foldedOrdinary_tensor]
  exact foldedOrdinary_repeat C Y u hY

/-- The split coefficient tensor of a full pencil is full at every repeated generic size
when the fixed tuple preserves fullness of split pencils. -/
theorem foldedSplit_generic_multiples {D J : Type*} [DivisionRing D] [Fintype J] [DecidableEq J]
    (ρ : D →+* Matrix J J F) (Y : Fin l → Matrix (Fin h) (Fin h) F) {bound a : ℕ}
    (hY : FixedJoin.SplitPreservesFullness ρ (optLetter Y) bound) (ha : a ≤ bound)
    (C : Option (Fin l) → Matrix (Fin a) (Fin a) D)
    (hC : IsUnit (evalDivisionPencil MNSeries.C C magnusLetter)) (u : ℕ) :
    IsUnit (flatMat (evalPencilR (fun i => FixedJoin.splitCoeffs ρ (C i))
      (genMatrix F l (h * u)))) :=
  foldedOrdinary_generic_multiples _ Y u (hY ha C hC)

end Counting
