module

public import SchubertCounting.Paper.CountingUniversalTupleFullness

/-! # Reflection of fixed-substitution fullness along coefficient embeddings -/

@[expose] public section

namespace Counting

open Matrix Module SkewFields

variable {D E : Type*} [DivisionRing D] [DivisionRing E] {l h s : ℕ}

/-- A uniform fullness certificate over an extended division ring descends through the embedding. -/
theorem foldedPreservesFullness_of_map (f : D →+* E)
    (Y : Option (Fin l) → Matrix (Fin h) (Fin h) D)
    (h : FixedJoin.PreservesFullness (RingHom.id E) (fun i => (Y i).map f) s) :
    FixedJoin.PreservesFullness (RingHom.id D) Y s := by
  intro a ha C hC
  have hE := h ha (fun i => (C i).map f) (foldedMap_magnus_full f C hC)
  have he : (divisionPencilTensor (RingHom.id D) C Y).map f =
      divisionPencilTensor (RingHom.id E) (fun i => (C i).map f) (fun i => (Y i).map f) := by
    refine Matrix.ext fun p q => ?_
    simp only [divisionPencilTensor, RingHom.id_apply, Matrix.map_apply, map_sum, map_mul]
  rw [← he, isUnit_iff_rightNullity_eq_zero, rightNullity_map_ringHom] at hE
  exact (isUnit_iff_rightNullity_eq_zero _).mpr hE

end Counting
