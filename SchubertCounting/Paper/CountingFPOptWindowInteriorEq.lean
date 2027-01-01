module

public import SchubertCounting.Paper.CountingFPOptWindowInteriorFP

/-!
# Correctness of the numbered interior test

The row index for the first or last degree in a coordinate is the row-major index of
that position. Transporting the zero tests through this numbering gives the interior
inclusions for the lifted lattice.
-/

@[expose] public section

namespace Counting.OptFP

open Matrix SkewFields

variable {D : Type} [DivisionRing D] {s l k : ℕ}

private theorem windowLowRow_eq (hl : 0 < l) (i : Fin s) :
    (finProdFinEquiv (i, firstSlot hl)).val = windowLowRow l i.val := by
  change 0 + (2 * l) * i.val = i.val * (2 * l)
  rw [zero_add, Nat.mul_comm]

private theorem windowHighRow_eq (hl : 0 < l) (i : Fin s) :
    (finProdFinEquiv (i, lastSlot hl)).val = windowHighRow l i.val := by
  change (2 * l - 1) + (2 * l) * i.val = i.val * (2 * l) + (2 * l - 1)
  ac_rfl

/-- The numbered test gives exactly the interior property for a normalized window basis. -/
theorem windowInteriorS_iff (hl : 0 < l) (B : Matrix (Fin s × Fin (2 * l)) (Fin k) D)
    (rows : Fin k → Fin s × Fin (2 * l)) (hId : B.submatrix rows id = 1)
    (r : ℕ → ℕ) (zero : ℕ → ℕ → Bool)
    (hr : ∀ j : Fin k, r j = (finProdFinEquiv (rows j)).val)
    (hZero : ∀ (a : Fin s × Fin (2 * l)) (j : Fin k),
      zero (finProdFinEquiv a).val j = true ↔ B a j = 0) :
    windowInteriorS r zero s l k = true ↔
      IsInterior l (winPre l (LinearMap.range (mulVecRight B))) := by
  rw [windowInteriorS, decide_eq_true_iff, interior_normRange_iff hl hId]
  constructor
  · rintro ⟨hTop, hBot⟩
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · obtain ⟨j, hj, hp, hcol⟩ := hTop i.val i.isLt
      let J : Fin k := ⟨j, hj⟩
      have hpos : rows J = (i, lastSlot hl) := by
        apply finProdFinEquiv.injective
        apply Fin.ext
        rw [← hr, windowHighRow_eq]
        exact hp
      refine ⟨J, hpos, fun a ha => (hZero a J).mp ?_⟩
      refine hcol (finProdFinEquiv a).val (finProdFinEquiv a).isLt fun he => ?_
      apply ha
      exact finProdFinEquiv.injective (Fin.ext (he.trans (windowHighRow_eq hl i).symm))
    · apply (hZero (i, firstSlot hl) j).mp
      rw [windowLowRow_eq]
      exact hBot i.val i.isLt j.val j.isLt
  · rintro ⟨hTop, hBot⟩
    refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩
    · let I : Fin s := ⟨i, hi⟩
      obtain ⟨j, hp, hcol⟩ := hTop I
      refine ⟨j.val, j.isLt, ?_, fun u hu hn => ?_⟩
      · rw [hr, hp, windowHighRow_eq]
      · let a := finProdFinEquiv.symm (⟨u, hu⟩ : Fin (s * (2 * l)))
        have ha : (finProdFinEquiv a).val = u :=
          congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨u, hu⟩)
        have hne : a ≠ (I, lastSlot hl) := by
          intro he
          exact hn (ha.symm.trans (by rw [he, windowHighRow_eq]))
        exact ha ▸ (hZero a j).mpr (hcol a hne)
    · let I : Fin s := ⟨i, hi⟩
      let J : Fin k := ⟨j, hj⟩
      have hh := (hZero (I, firstSlot hl) J).mpr (hBot I J)
      rw [windowLowRow_eq] at hh
      exact hh

end Counting.OptFP

