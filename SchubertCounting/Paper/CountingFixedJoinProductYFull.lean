module

public import SchubertCounting.Paper.CountingFixedJoinProductYOrder

/-! # Exact second-list update from fixed-tuple fullness -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix

variable {E : Type} [Field E] [DecidableEq E] {ι : Type*} {κ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ]
  {s hX hY N bound : ℕ}

omit [DecidableEq E] [WellFoundedLT κ] in
private theorem productYSection_isUnit_iff
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint ι) (y : JoinPoint κ) :
    IsUnit (tensMat (productYCoeffs C TX eX x) (joinPointTuple TY eY y)) ↔
      IsUnit (productLaurPencil C TX TY eX eY (x, y)) := by
  let e := productYSectionIndex (s := s) (hX := hX) (hY := hY) x y
  rw [← productYCoeffs_eval]
  constructor
  · intro h
    have h' := h.map (Matrix.reindexRingEquiv (Laur E) e)
    change IsUnit (((productLaurPencil C TX TY eX eY (x, y)).submatrix e e).submatrix e.symm e.symm)
      at h'
    have he : ((productLaurPencil C TX TY eX eY (x, y)).submatrix e e).submatrix e.symm e.symm =
        productLaurPencil C TX TY eX eY (x, y) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rwa [he] at h'
  · intro h
    exact h.map (Matrix.reindexRingEquiv (Laur E) e.symm)

omit [DecidableEq E] in
/-- Each fixed first-factor entry gives a solvable second-list readback system. -/
theorem productYReadbacks_of_fixedFullness
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → Laur E)
    (hFixed : PreservesFullness (RingHom.id E) (optLetter TY) bound)
    (hs : 0 < s) (hSize : 2 * hX * s + 1 ≤ bound)
    (bit : Option κ → Bool) (b : ℕ) (hBudget : 2 * hX * s ≤ b)
    (hOld : ∀ p, IsUnit (productLaurPencil C TX TY eX eY p))
    (hInt : ∀ p, IsIntMat (productLaurOutput C TX TY eX eY u v p)) :
    (∀ p, IsUnit (productLaurPencil (productYBitCoeffs bit C) TX TY eX eY p)) ∧
      (∀ p i j, FixedJoinReadback
      (yJoinWindows (productLaurentWindows N (productLaurOutput C TX TY eX eY u v))
          p.1 i j) eY b bit
      (joinPointTuple TY eY p.2)
      (Matrix.of fun a c => truncColumns N
        (piScale (2 * (b : ℤ)) (productLaurOutput (productYBitCoeffs bit C) TX TY eX eY u v p))
          ((i, a.1), a.2) (j, c))) := by
  have hp (x : JoinPoint ι) : 0 < s * x.size hX := by
    have hh : 0 < hX := Nat.zero_lt_of_lt eX.isLt
    apply Nat.mul_pos hs
    cases x <;> simp only [JoinPoint.size] <;> omega
  have hBound (x : JoinPoint ι) : s * x.size hX ≤ 2 * hX * s := by
    have hx : x.size hX ≤ 2 * hX := by
      cases x <;> simp only [JoinPoint.size] <;> omega
    simpa only [Nat.mul_comm s] using Nat.mul_le_mul_left s hx
  have hBase (x : JoinPoint ι) : IsUnit (tensMat (productYCoeffs C TX eX x) (optLetter TY)) :=
    (productYSection_isUnit_iff C TX TY eX eY x .base).mpr (hOld (x, .base))
  have hNewSection (p : JoinPoint ι × JoinPoint κ) : IsUnit
      (tensMat (productYCoeffs (productYBitCoeffs bit C) TX eX p.1)
          (joinPointTuple TY eY p.2)) := by
    rw [productYCoeffs_bit]
    exact scalarSection_bit_isUnit TY eY p.2 hFixed (hp p.1) (by have := hBound p.1; omega)
      (productYCoeffs C TX eX p.1) bit (hBase p.1)
  have hNew (p : JoinPoint ι × JoinPoint κ) : IsUnit
      (productLaurPencil (productYBitCoeffs bit C) TX TY eX eY p) :=
    (productYSection_isUnit_iff _ TX TY eX eY p.1 p.2).mp (hNewSection p)
  let J := fun x => (hBase x).unit
  let A := fun p => (hNewSection p).unit
  refine ⟨hNew, ?_⟩
  intro p a c
  have hSize' : s * p.1.size hX + 1 ≤ bound := by have := hBound p.1; omega
  have hA : (A p).val =
      tensMat (fun i => piScale ((bit i).toNat : ℤ) (productYCoeffs C TX eX p.1 i))
        (joinPointTuple TY eY p.2) :=
    (hNewSection p).unit_spec.trans (congrArg (fun D => tensMat D (joinPointTuple TY eY p.2))
      (productYCoeffs_bit bit C TX eX p.1))
  have hOrder := YSectionOrderComparisons_of_fullness TY eY p.2 hFixed (hp p.1)
    hSize' b ((hBound p.1).trans hBudget) (productYCoeffs C TX eX p.1) bit
    (J p.1) (A p) (hBase p.1).unit_spec hA (productYEnd p.1 a u) (productYEnd p.1 c v)
  exact productYTable_readback C TX TY eX eY p.1 p.2 u v a c bit b (J p.1) (A p)
    (hBase p.1).unit_spec (hNewSection p).unit_spec (fun y => hOld (p.1, y)) (hNew p)
    (fun y => hInt (p.1, y)) hOrder

/-- The second-list finite solver gives the exact normalized product windows. Fullness at
the old points and the fixed tuple's state bound suffice for all of its section solves. -/
theorem updateYTables_of_fixedFullness
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → Laur E)
    (hFixed : PreservesFullness (RingHom.id E) (optLetter TY) bound)
    (hs : 0 < s) (hSize : 2 * hX * s + 1 ≤ bound)
    (bit : Option κ → Bool) (b : ℕ) (hBudget : 2 * hX * s ≤ b)
    (hOld : ∀ p, IsUnit (productLaurPencil C TX TY eX eY p))
    (hInt : ∀ p, IsIntMat (productLaurOutput C TX TY eX eY u v p)) :
    (∀ p, IsUnit (productLaurPencil (productYBitCoeffs bit C) TX TY eX eY p)) ∧
      updateYTables TY eY b bit (productLaurentWindows N (productLaurOutput C TX TY eX eY u v)) =
        productLaurentWindows N
          (fun p => piScale (2 * (b : ℤ))
              (productLaurOutput (productYBitCoeffs bit C) TX TY eX eY u v p)) := by
  obtain ⟨hUnit, hRead⟩ := productYReadbacks_of_fixedFullness (N := N) C TX TY eX eY u v hFixed hs
    hSize bit b hBudget hOld hInt
  exact ⟨hUnit, updateYTables_eq _ _ _ _ _ _ hRead⟩

end Counting.FixedJoin
