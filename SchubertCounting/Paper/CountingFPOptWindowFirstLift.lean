module

public import SchubertCounting.Paper.CountingFPOptWindowFirst

/-!
# Lifting the computed window pivots

Interior gives a pivot in every coordinate. Selecting the first such pivot in the
numbered row order and lifting its column gives the required strict basis.
-/

@[expose] public section

namespace Counting.OptFP

open Matrix SkewFields

variable {D : Type} [DivisionRing D] {s l k : ℕ}

/-- The first-pivot search determines a strict window basis and its diagonal orders. -/
theorem windowFirstLift_spec (hl : 0 < l) (B : Matrix (Fin s × Fin (2 * l)) (Fin k) D)
    (rows : Fin k → Fin s × Fin (2 * l)) (hId : B.submatrix rows id = 1)
    (hLead : ∀ q j, finProdFinEquiv q < finProdFinEquiv (rows j) → B q j = 0)
    (hMono : StrictMono fun j => finProdFinEquiv (rows j)) (r : ℕ → ℕ)
    (hr : ∀ j : Fin k, r j = (finProdFinEquiv (rows j)).val)
    (hStable : ShiftStable l (LinearMap.range (mulVecRight B)))
    (hInt : IsInterior l (winPre l (LinearMap.range (mulVecRight B)))) :
    ∃ (p : Fin s → Fin (2 * l)) (cols : Fin s → Fin k),
      (∀ i : Fin s, (cols i).val = windowFirstCol r l k i.val) ∧
      (∀ i : Fin s, (p i).val = windowFirstSlot r l k i.val) ∧
      IsStrictBasis (winPre l (LinearMap.range (mulVecRight B)))
        (windowLiftBasis B p cols) (fun i => windowDegree l (p i)) := by
  have hEx (i : Fin s) : ∃ j, (rows j).1 = i := by
    obtain ⟨j, hj⟩ := windowPivot_last hl hId hLead hInt i
    exact ⟨j, congrArg Prod.fst hj⟩
  choose hv hval using fun i => windowFirstCol_spec rows hMono r hr i (hEx i)
  let cols : Fin s → Fin k := fun i => ⟨windowFirstCol r l k i.val, hv i⟩
  let p : Fin s → Fin (2 * l) := fun i => (rows (cols i)).2
  refine ⟨p, cols, fun _ => rfl, fun i => (hval i).2.1, ?_⟩
  apply isStrictBasis_windowLift B rows p cols hId hLead hStable
  · exact fun i => Prod.ext (hval i).1 rfl
  · exact fun i => (hval i).2.2

end Counting.OptFP

