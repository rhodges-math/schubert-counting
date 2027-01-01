module

public import SchubertCounting.Paper.CountingTensorPencilRank
public import SchubertCounting.Paper.CountingLetterRankFamily

/-! # Common generic points for finite families of affine pencils -/

@[expose] public section

namespace Counting

open Matrix SkewFields

noncomputable section

variable {k J : Type} [Field k] [Finite k] [Fintype J] [DecidableEq J] {g r : ℕ}

/-- A full two-group affine square has a full ordinary tensor point over the original field. -/
theorem exists_full_twoGroupTensorOrd {n : Type} [Fintype n] [DecidableEq n]
    (C : Option (Fin g ⊕ Fin r) → Matrix n n k)
    (hC : IsUnit (evalDivisionPencil TwoGroupField.const C TwoGroupField.letter)) :
    ∃ (a b : ℕ) (X : Fin g → Matrix (Fin a) (Fin a) k) (Y : Fin r → Matrix (Fin b) (Fin b) k),
      0 < a ∧ 0 < b ∧ IsUnit (twoGroupTensorOrd C X Y) := by
  let B := fun j => (C j).map (MNSeries.C (G := Multiplicative ℤ))
  have hB : IsUnit (twoGroupPencilLaur B) := by
    change IsUnit (twoGroupPencilLaur (fun j => (C j).map MNSeries.C))
    rw [twoGroupPencilLaur_C]
    exact hC.map MNSeries.C.mapMatrix
  obtain ⟨a, b, X, Y, ha, hb, he⟩ := exists_twoGroupTensor_order_eq B
  obtain ⟨d, hd⟩ := exists_isOrdDet hB
  have hU : IsUnit (twoGroupTensorLaur B X Y) := by
    by_contra hn
    rw [detOrder_eq_top_iff.mpr hn, detOrder_eq_finite hd] at he
    exact WithTop.top_ne_coe he
  have e : twoGroupTensorLaur B X Y = (twoGroupTensorOrd C X Y).map MNSeries.C := by
    change twoGroupTensorLaur (fun j => (C j).map (MNSeries.C.comp (algebraMap k k))) X Y = _
    exact twoGroupTensorLaur_C C X Y
  rw [e] at hU
  exact ⟨a, b, X, Y, ha, hb, (SkewFields.isUnit_map_iff _ _).mp hU⟩

/-- A finite family of full two-group affine squares has a common ordinary tensor point. -/
theorem exists_full_twoGroupTensorOrd_family {n : J → Type} [∀ j, Fintype (n j)]
    [∀ j, DecidableEq (n j)] (C : (j : J) → Option (Fin g ⊕ Fin r) → Matrix (n j) (n j) k)
    (hC : ∀ j, IsUnit (evalDivisionPencil TwoGroupField.const (C j) TwoGroupField.letter)) :
    ∃ (a b : ℕ) (X : Fin g → Matrix (Fin a) (Fin a) k) (Y : Fin r → Matrix (Fin b) (Fin b) k),
      0 < a ∧ 0 < b ∧ ∀ j, IsUnit (twoGroupTensorOrd (C j) X Y) := by
  let B : Option (Fin g ⊕ Fin r) → Matrix (Σ j, n j) (Σ j, n j) k :=
    fun i => blockDiagonal' fun j => C j i
  have hB : IsUnit (evalDivisionPencil TwoGroupField.const B TwoGroupField.letter) := by
    dsimp only [B]
    rw [evalDivisionPencil_block]
    exact (Pi.isUnit_iff.mpr hC).map (blockDiagonal'RingHom n _)
  obtain ⟨a, b, X, Y, ha, hb, hZ⟩ := exists_full_twoGroupTensorOrd B hB
  let e : ((Σ j, n j) × Fin b) × Fin a ≃ (Σ j, (n j × Fin b) × Fin a) :=
    ((Equiv.sigmaProdDistrib n (Fin b)).prodCongr (Equiv.refl (Fin a))).trans
      (Equiv.sigmaProdDistrib (fun j => n j × Fin b) (Fin a))
  have he : reindex e e (twoGroupTensorOrd B X Y) =
      blockDiagonal' (fun j => twoGroupTensorOrd (C j) X Y) := by
    refine Matrix.ext fun ⟨j, ⟨p, v⟩, w⟩ ⟨i, ⟨q, u⟩, t⟩ => ?_
    change twoGroupTensorOrd B X Y ((⟨j, p⟩, v), w) ((⟨i, q⟩, u), t) = _
    by_cases hji : j = i
    · subst i
      simp [twoGroupTensorOrd_apply, B, blockDiagonal'_apply_eq]
    · simp [twoGroupTensorOrd_apply, B, blockDiagonal'_apply_ne _ _ _ hji]
  have huu : IsUnit (blockDiagonal' (fun j => twoGroupTensorOrd (C j) X Y)) := by
    rw [← he]
    exact hZ.map (Matrix.reindexRingEquiv _ e).toRingHom
  exact ⟨a, b, X, Y, ha, hb, fun j => isUnit_divisionBlock_of_isUnit _ huu j⟩

/-- In some positive factor sizes every square in a finite full family remains full at the
common generic tensor point. -/
theorem exists_full_twoGroupTensorGeneric_family {n : J → Type} [∀ j, Fintype (n j)]
    [∀ j, DecidableEq (n j)] (C : (j : J) → Option (Fin g ⊕ Fin r) → Matrix (n j) (n j) k)
    (hC : ∀ j, IsUnit (evalDivisionPencil TwoGroupField.const (C j) TwoGroupField.letter)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      ∀ j, IsUnit (flatMat (evalPencilR (C j) (tensorGenericLetters k (Fin g) (Fin r) a b))) := by
  obtain ⟨a, b, X, Y, ha, hb, hZ⟩ := exists_full_twoGroupTensorOrd_family C hC
  exact ⟨a, b, ha, hb, fun j => isUnit_tensor_generic (C j) X Y (hZ j)⟩

end

end Counting
