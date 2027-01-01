module

public import SchubertCounting.Paper.CountingLetterRankAttain
public import SchubertCounting.Paper.CountingLetterRankTwoOrder

/-! # The minimum normalized ordinary determinant order

Choose a full point on the last group's reduction, then repeat on the
remaining first-group pencil. Singular pencils give infinite order at all
positive factor sizes.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields

noncomputable section

variable {k : Type} [Field k] [Finite k] {r : ℕ} {κ n : Type}
  [Fintype κ] [LinearOrder κ] [WellFoundedLT κ] [Fintype n] [DecidableEq n]

/-- Two groups have a minimizing pair of constant matrix tuples over the original field. -/
theorem exists_twoGroupTensor_order_eq (C : Option (Fin r ⊕ κ) → Matrix n n (Laur k)) :
    ∃ (a b : ℕ) (X : Fin r → Matrix (Fin a) (Fin a) k) (Y : κ → Matrix (Fin b) (Fin b) k),
      0 < a ∧ 0 < b ∧ detOrder (twoGroupTensorLaur C X Y) =
        scaleDetOrder (a * b) (detOrder (twoGroupPencilLaur C)) := by
  by_cases hC : IsUnit (twoGroupPencilLaur C)
  · obtain ⟨d, hd⟩ := exists_isOrdDet hC
    rw [twoGroupPencilLaur_eq_second] at hC
    obtain ⟨b, Y, hb, hY⟩ := exists_letterTensorLaur_order_eq (secondGroupLaurCoeffs C) hC
    change detOrder (letterTensorLaur (RingHom.id _) (secondGroupLaurCoeffs C)
      (fun i => (optLetter Y i).map FreeExtension.coeffIncl)) = _ at hY
    rw [← rationalLetterPencilLaur_firstGroupAt C Y] at hY
    have hY' : detOrder (rationalLetterPencilLaur (firstGroupCoeffsAt C Y)) =
        scaleDetOrder b (detOrder (twoGroupPencilLaur C)) :=
      hY.trans (congrArg (fun A => scaleDetOrder b (detOrder A))
        (twoGroupPencilLaur_eq_second C).symm)
    have hsub : IsUnit (rationalLetterPencilLaur (firstGroupCoeffsAt C Y)) := by
      by_contra hn
      rw [detOrder_eq_top_iff.mpr hn, detOrder_eq_finite hd] at hY'
      exact WithTop.top_ne_coe hY'
    obtain ⟨a, X, ha, hX⟩ := exists_scalarTensorLaur_order_eq (firstGroupCoeffsAt C Y) hsub
    refine ⟨a, b, X, Y, ha, hb, ?_⟩
    rw [twoGroupTensorLaur, hX, hY', scaleDetOrder_comp]
  · let X : Fin r → Matrix (Fin 1) (Fin 1) k := fun _ => 0
    let Y : κ → Matrix (Fin 1) (Fin 1) k := fun _ => 0
    have hp : 0 < (1 : ℕ) := Nat.zero_lt_one
    refine ⟨1, 1, X, Y, hp, hp, ?_⟩
    have h := twoGroupTensor_order_le C X Y hp hp
    refine le_antisymm ?_ h
    rw [detOrder_eq_top_iff.mpr hC]
    exact le_top

/-- Normalized ordinary determinant orders from constant tensor substitutions over finite
extensions of the ground field. -/
def twoGroupSubstitutionOrders (C : Option (Fin r ⊕ κ) → Matrix n n (Laur k)) :
    Set (WithTop ℚ) :=
  {x | ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra k K)
      (a b : ℕ) (X : Fin r → Matrix (Fin a) (Fin a) K) (Y : κ → Matrix (Fin b) (Fin b) K),
    0 < a ∧ 0 < b ∧ x = normalizedDetOrder (a * b)
      (ordL (detL (twoGroupTensorLaur (fun j => (C j).map (mapL (algebraMap k K))) X Y)))}

/-- The generic Laurent determinant order is the minimum normalized ordinary determinant
order over all positive tensor sizes and finite ground-field extensions. -/
theorem twoGroup_order_isLeast (C : Option (Fin r ⊕ κ) → Matrix n n (Laur k)) :
    IsLeast (twoGroupSubstitutionOrders C)
      (WithTop.map (fun x : ℤ => (x : ℚ)) (detOrder (twoGroupPencilLaur C))) := by
  constructor
  · obtain ⟨a, b, X, Y, ha, hb, h⟩ := exists_twoGroupTensor_order_eq C
    refine ⟨k, inferInstance, inferInstance, inferInstance, a, b, X, Y, ha, hb, ?_⟩
    have hId : (fun j => (C j).map (mapL (algebraMap k k))) = C := by
      funext i
      refine Matrix.ext fun p q => laur_ext fun j => ?_
      simp [Matrix.map_apply, coeffL_mapL]
    rw [hId, ← detOrder_eq_ordL_detL, h, normalizedDetOrder_scale (Nat.mul_pos ha hb)]
  · rintro x ⟨K, _, _, _, a, b, X, Y, ha, hb, rfl⟩
    exact twoGroupTensor_normalized_ge (algebraMap k K) C X Y ha hb

end

end Counting
