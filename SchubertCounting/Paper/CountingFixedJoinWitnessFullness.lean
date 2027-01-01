module

public import SchubertCounting.Paper.CountingFixedJoinWitnessSplit

/-! # Fullness of the passive Laurent models -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E D S ι m : Type} [DivisionRing E] [DivisionRing D] [DivisionRing S]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype m] [DecidableEq m]
  {h bound : ℕ}

local notation "G" => MNSeries (CostGroup ι 0) E

/-- A full tensor point of positive copy size certifies generic fullness, also for a
pencil indexed by a finite type other than an ordinal. -/
theorem letterPencilLaur_isUnit_of_tensor (ψ : E →+* S)
    (Y : Option ι → Matrix (Fin h) (Fin h) S) (hh : 0 < h)
    (hY : ∀ l a b c, Commute (Y l a b) (ψ c)) (C : Option ι → Matrix m m (Laur E))
    (hEval : IsUnit (letterTensorLaur ψ C Y)) : IsUnit (letterPencilLaur C) := by
  by_contra hn
  let e : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  let eS := Equiv.prodCongr e (Equiv.refl (Fin h))
  have hSing : ¬ IsUnit (letterPencilLaur fun l => (C l).submatrix e e) := by
    intro hc
    change IsUnit ((letterPencilLaur C).submatrix e e) at hc
    exact hn ((isUnit_map_iff (Matrix.reindexRingEquiv (Laur G) e.symm) _).mp hc)
  have hTensor := letterTensorLaur_singular ψ _ hSing Y hh hY
  exact hTensor (hEval.map (Matrix.reindexRingEquiv (Laur S) eS.symm))

/-- Generic fullness and fullness over the passive division-ring model agree at a
split tuple preserving fullness through the denominator size. -/
theorem passiveSplit_evaluation_isUnit_iff (ρ : D →+* Matrix (Fin h) (Fin h) S)
    (φ : E →+* D) (ψ : E →+* S) (hφ : ∀ x, ρ (φ x) = Matrix.scalar (Fin h) (ψ x))
    (Y : ι → D) (hh : 0 < h)
    (hFull : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) bound)
    (hY : ∀ l a b c, Commute (optLetter (fun l => ρ (Y l)) l a b) (ψ c))
    (hm : Fintype.card m ≤ bound) (C : Option ι → Matrix m m (Laur E)) :
    IsUnit (evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l))) ↔
        IsUnit (letterPencilLaur C) := by
  let A := evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l))
  let Y' := optLetter (fun l => ρ (Y l))
  have he : laurRegularFlat ρ A = letterTensorLaur ψ C Y' :=
    laurRegularFlat_evalDivisionPencil ρ φ ψ hφ C Y
  constructor
  · rintro ⟨B, hB⟩
    have hb := (laurRegularFlatUnit ρ B).isUnit
    change IsUnit (laurRegularFlat ρ B.val) at hb
    rw [hB, he] at hb
    exact letterPencilLaur_isUnit_of_tensor ψ Y' hh hY C hb
  · intro hC
    have hEval := isUnit_letterTensorLaur_of_fullness ψ Y' hY hFull hm C hC
    by_contra hn
    have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
    have hd := detOrder_laurRegularFlat ρ A
    change ¬ IsUnit A at hn
    rw [he, detOrder_eq_top_iff.mpr hn] at hd
    exact (detOrder_eq_top_iff.mp hd) hEval

end Counting.FixedJoin
