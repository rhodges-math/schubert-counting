module

public import SchubertCounting.Paper.CountingFixedJoinWitnessFullness
public import SchubertCounting.Paper.CountingFixedJoinProductXPassive

/-! # Determinant-order transfer through the passive coefficient model -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

/-- Scaling an order by the positive copy dimension is injective, including at infinity. -/
theorem scaleDetOrder_injective_of_pos {h : ℕ} (hh : 0 < h) :
    Function.Injective (scaleDetOrder h) := by
  have hn : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
  intro x y he
  cases x using WithTop.recTopCoe <;> cases y using WithTop.recTopCoe
  · rfl
  · exact (WithTop.top_ne_coe he).elim
  · exact (WithTop.coe_ne_top he).elim
  · exact congrArg (fun z : ℤ => (z : WithTop ℤ))
      ((mul_right_inj' hn).mp (WithTop.coe_eq_coe.mp he))

section Transfer

variable {E D S : Type} [Field E] [DivisionRing D] [DivisionRing S]
variable {ι : Type} [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
variable {m : Type} [Fintype m] [DecidableEq m] {h bound : ℕ}

/-- A tuple preserving fullness gives the determinant order times the copy dimension. -/
theorem detOrder_letterTensorLaur_of_fullness (φ : D →+* S)
    (X : Option ι → Matrix (Fin h) (Fin h) S) (hh : 0 < h)
    (hX : ∀ l a b c, Commute (X l a b) (φ c)) (hFull : PreservesFullness φ X bound)
    (hm : Fintype.card m ≤ bound) (C : Option ι → Matrix m m (Laur D)) :
    detOrder (letterTensorLaur φ C X) = scaleDetOrder h (detOrder (letterPencilLaur C)) := by
  by_cases hC : IsUnit (letterPencilLaur C)
  · obtain ⟨d, hd⟩ := exists_isOrdDet hC
    rw [detOrder_eq_finite hd]
    exact letterTensorOrder_eq_of_fullness φ X hX hFull hm C hd
  · have hT : ¬ IsUnit (letterTensorLaur φ C X) :=
      fun ht => hC (letterPencilLaur_isUnit_of_tensor φ X hh hX C ht)
    rw [detOrder_eq_top_iff.mpr hC, detOrder_eq_top_iff.mpr hT]
    rfl

variable {K : Type} [Field K]

/-- A passive division-ring tuple with a full split realization preserves the unscaled
generic determinant order. -/
theorem detOrder_passiveSplit_evaluation (ρ : D →+* Matrix (Fin h) (Fin h) K)
    (φ : E →+* D) (ψ : E →+* K) (hφ : ∀ x, ρ (φ x) = Matrix.scalar (Fin h) (ψ x))
    (Y : ι → D) (hh : 0 < h)
    (hFull : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) bound)
    (hm : Fintype.card m ≤ bound) (C : Option ι → Matrix m m (Laur E)) :
    detOrder (evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l))) =
      detOrder (letterPencilLaur C) := by
  let _ : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  let A := evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l))
  have hA := detOrder_laurRegularFlat ρ A
  rw [laurRegularFlat_evalDivisionPencil ρ φ ψ hφ C Y, Fintype.card_fin] at hA
  refine (scaleDetOrder_injective_of_pos hh) (hA.symm.trans ?_)
  exact detOrder_letterTensorLaur_of_fullness ψ (optLetter (fun l => ρ (Y l))) hh
    (fun _ _ _ _ => mul_comm _ _) hFull hm C

end Transfer

section Products

variable {E D K ι κ : Type} [Field E] [DivisionRing D] [Field K] [Algebra E D]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ]
  {s hX hY h active passive fixed : ℕ}

/-- Evaluate the active factor at its fixed tuple, then compare the generic and split
versions of the remaining passive pencil. -/
theorem detOrder_activeXCoeffs (ρ : D →+* Matrix (Fin h) (Fin h) K)
    (ψ : E →+* K) (hφ : ∀ a, ρ ((algebraMap E D) a) = Matrix.scalar (Fin h) (ψ a))
    (Y : κ → D) (hh : 0 < h) (hx : 0 < hX)
    (hPassive : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) passive)
    (hSize : s * hX ≤ passive)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E)
    (hActive : PreservesFullness (RingHom.id D)
        (fun l => (optLetter TX l).map (algebraMap E D)) active)
    (hs : s ≤ active) :
    detOrder (letterPencilLaur (passiveXCoeffs C (optLetter TX))) =
      scaleDetOrder hX (detOrder (letterPencilLaur (activeXCoeffs C Y))) := by
  rw [← detOrder_passiveSplit_evaluation ρ (algebraMap E D) ψ hφ Y hh hPassive
    (by simpa using hSize) (passiveXCoeffs C (optLetter TX)),
    evalDivisionPencil_passiveXCoeffs C (optLetter TX) rfl Y]
  have he := letterTensorLaur_eq_tensMat_reindex (activeXCoeffs C Y) (optLetter TX)
    (Equiv.refl (Fin hX))
  change letterTensorLaur (RingHom.id D) (activeXCoeffs C Y)
    (fun l => (optLetter TX l).map (algebraMap E D)) =
        tensMat (activeXCoeffs C Y) (optLetter TX) at he
  rw [← he]
  exact detOrder_letterTensorLaur_of_fullness (RingHom.id D)
    (fun l => (optLetter TX l).map (algebraMap E D)) hx
    (fun l a b d => Algebra.commutes (optLetter TX l a b) d) hActive (by simpa using hs) _

/-- Both fixed factors preserve the determinant order of the active pencil after
normalization by their product dimension. -/
theorem detOrder_productLaurPencil_base (ρ : D →+* Matrix (Fin h) (Fin h) K)
    (ψ : E →+* K) (hφ : ∀ a, ρ ((algebraMap E D) a) = Matrix.scalar (Fin h) (ψ a))
    (Y : κ → D) (hh : 0 < h)
    (hPassive : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) passive)
    (hp : s * hX ≤ passive)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY)
    (hActive : PreservesFullness (RingHom.id D)
        (fun l => (optLetter TX l).map (algebraMap E D)) active)
    (ha : s ≤ active)
    (hFixed : PreservesFullness (RingHom.id E) (optLetter TY) fixed)
    (hf : s * hX ≤ fixed) :
    detOrder (productLaurPencil C TX TY eX eY (.base, .base)) =
      scaleDetOrder (hY * hX) (detOrder (letterPencilLaur (activeXCoeffs C Y))) := by
  let e := Equiv.prodAssoc (Fin s) (Fin hX) (Fin hY)
  let M : Matrix (Fin s × (Fin hX × Fin hY)) (Fin s × (Fin hX × Fin hY)) (Laur E) :=
    productLaurPencil C TX TY eX eY (.base, .base)
  let B := passiveXCoeffs C (optLetter TX)
  have he : M.submatrix e e = letterTensorLaur (RingHom.id E) B (optLetter TY) :=
    letterTensorLaur_passiveXCoeffs C TX TY eX eY .base .base
  have hFixedOrd := detOrder_letterTensorLaur_of_fullness (RingHom.id E) (optLetter TY)
    (Nat.zero_lt_of_lt eY.isLt) (fun _ _ _ _ => mul_comm _ _) hFixed (by simpa using hf) B
  change detOrder M = _
  calc
    detOrder M = detOrder (M.submatrix e e) := (detOrder_submatrix_equiv M e).symm
    _ = detOrder (letterTensorLaur (RingHom.id E) B (optLetter TY)) := congrArg detOrder he
    _ = scaleDetOrder hY (detOrder (letterPencilLaur B)) := hFixedOrd
    _ = _ := by
      rw [show B = passiveXCoeffs C (optLetter TX) from rfl,
        detOrder_activeXCoeffs ρ ψ hφ Y hh (Nat.zero_lt_of_lt eX.isLt) hPassive hp C TX hActive ha,
        scaleDetOrder_comp]

end Products

end Counting.FixedJoin
