module

public import SchubertCounting.Paper.CountingSpanInsert

/-! # Embedding the leading square during full insertion -/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K : Type*}

section

variable [Ring K]

/-- Extend a leading square by an extra identity row and column. -/
def insertionExtendLeading (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  fun i j => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j)
    (fun i => Fin.lastCases 0 (A i) j) i

/-- Extending the identity gives the identity. -/
theorem insertionExtendLeading_one :
    insertionExtendLeading (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun _ => ?_) i <;> refine Fin.lastCases ?_ (fun _ => ?_) j <;>
    simp [insertionExtendLeading, Matrix.one_apply]
  exact fun h => (Fin.castSucc_ne_last _) h.symm |>.elim

/-- Extending the leading square commutes with multiplication. -/
theorem insertionExtendLeading_mul (A B : Matrix (Fin n) (Fin n) K) :
    insertionExtendLeading (A * B) = insertionExtendLeading A * insertionExtendLeading B := by
  ext i j
  refine Fin.lastCases ?_ (fun _ => ?_) i <;> refine Fin.lastCases ?_ (fun _ => ?_) j <;>
    simp [insertionExtendLeading, Matrix.mul_apply, Fin.sum_univ_castSucc (n := n)]

/-- Extending a shear puts the same two supported coordinates into the leading square. -/
theorem insertionExtendLeading_shear (r c : Fin n) (q : K) :
    insertionExtendLeading (shear r c q) = shear r.castSucc c.castSucc q := by
  ext i j
  refine Fin.lastCases ?_ (fun _ => ?_) i <;> refine Fin.lastCases ?_ (fun _ => ?_) j <;>
    simp [insertionExtendLeading, shear, Matrix.one_apply, single_apply]
  exact fun h => (Fin.castSucc_ne_last _) h.symm |>.elim

end

/-- Removing the last insertion leaves its leading square and an identity row and column. -/
theorem stripLastInsertion_extendLeading [DivisionRing K]
    {L : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hL : IsLowerUni L)
    (hnz : ∀ j, L (Fin.last n) j ≠ 0) :
    stripLastInsertion L =
      insertionExtendLeading ((stripLastInsertion L).submatrix Fin.castSucc Fin.castSucc) := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [insertionExtendLeading, stripLastInsertion_last, hL.2]
    · simpa [insertionExtendLeading] using stripLastInsertion_bottom L j (hnz j.succ)
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [insertionExtendLeading, stripLastInsertion_last, hL.1 _ _ (Fin.castSucc_lt_last i)]
    · simp [insertionExtendLeading]

end Counting
