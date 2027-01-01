module

public import SchubertCounting.Paper.CountingFixedJoinDetTransfer
public import SchubertCounting.Paper.CountingLetterRankTwoGroup

/-! # Comparing the active split model with the intrinsic two-group determinant -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E D K : Type} [Field E] [DivisionRing D] [Field K] [Algebra E D]
  {g r s hX h active passive rational : ℕ}

private theorem firstGroupCoeffsAt_swap
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : Fin g → Matrix (Fin hX) (Fin hX) E) :
    firstGroupCoeffsAt (swapProductCoeffs C) TX = passiveXCoeffs C (optLetter TX) := by
  have hid (f : Laur E) : mapL (RingHom.id E) f = f := laur_ext fun _ => rfl
  funext l
  cases l with
  | none =>
      refine Matrix.ext fun p q => ?_
      simp only [firstGroupCoeffsAt, passiveXCoeffs, letterTensorLaur, divisionPencilTensor,
        Matrix.map_apply, hid, Matrix.of_apply]
      apply Finset.sum_congr rfl
      intro a _
      cases a <;> rfl
  | some l =>
      refine Matrix.ext fun p q => ?_
      by_cases hp : p.2 = q.2 <;>
        simp [firstGroupCoeffsAt, passiveXCoeffs, swapProductCoeffs, Matrix.one_apply, hp]

/-- The generic Laurent determinant order of the active pencil over a certified
passive split model equals the intrinsic order on the two groups. -/
theorem detOrder_activeXCoeffs_eq_twoGroup_swap (ρ : D →+* Matrix (Fin h) (Fin h) K)
    (ψ : E →+* K) (hφ : ∀ a, ρ ((algebraMap E D) a) = Matrix.scalar (Fin h) (ψ a))
    (Y : Fin r → D) (hh : 0 < h) (hx : 0 < hX)
    (hPassive : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) passive)
    (hp : s * hX ≤ passive)
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : Fin g → Matrix (Fin hX) (Fin hX) E)
    (hActive : PreservesFullness (RingHom.id D)
        (fun l => (optLetter TX l).map (algebraMap E D)) active)
    (ha : s ≤ active)
    (hRational : PreservesFullness (RingHom.id (FreeExtension E (Fin r)))
      (fun l => (optLetter TX l).map FreeExtension.coeffIncl) rational)
    (hr : s ≤ rational) :
    detOrder (letterPencilLaur (activeXCoeffs C Y)) =
      detOrder (twoGroupPencilLaur (swapProductCoeffs C)) := by
  let B := passiveXCoeffs C (optLetter TX)
  let L := secondGroupLaurCoeffs (swapProductCoeffs C)
  let X : Option (Fin g) → Matrix (Fin hX) (Fin hX) (FreeExtension E (Fin r)) :=
    fun l => (optLetter TX l).map FreeExtension.coeffIncl
  have hConst (l : Option (Fin g)) (a b : Fin hX) (d : FreeExtension E (Fin r)) :
      Commute (X l a b) d := FreeExtension.coeffIncl_central _ (mul_comm _) d
  have hB : detOrder (letterPencilLaur B) =
      scaleDetOrder hX (detOrder (twoGroupPencilLaur (swapProductCoeffs C))) := calc
    detOrder (letterPencilLaur B) = detOrder (rationalLetterPencilLaur B) := by
      rw [← rationalLetterPencilLaur_map, detOrder_mapL]
    _ = detOrder (letterTensorLaur (RingHom.id (FreeExtension E (Fin r))) L X) := by
      rw [show B = firstGroupCoeffsAt (swapProductCoeffs C) TX from
          (firstGroupCoeffsAt_swap C TX).symm,
        rationalLetterPencilLaur_firstGroupAt]
    _ = scaleDetOrder hX (detOrder (letterPencilLaur L)) :=
      detOrder_letterTensorLaur_of_fullness _ X hx hConst hRational (by simpa using hr) L
    _ = _ := by
      rw [← rationalLetterPencilLaur_map L, detOrder_mapL, twoGroupPencilLaur_eq_second]
  exact (scaleDetOrder_injective_of_pos hx)
    ((detOrder_activeXCoeffs ρ ψ hφ Y hh hx hPassive hp C TX hActive ha).symm.trans hB)

end Counting.FixedJoin
