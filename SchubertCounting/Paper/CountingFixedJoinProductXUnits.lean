module

public import SchubertCounting.Paper.CountingFixedJoinProductXDigit
public import SchubertCounting.Paper.CountingFixedJoinProductXOrder
public import SchubertCounting.Paper.CountingFixedJoinWitnessFullness

/-! # Fullness after the first-list digit at all product table points -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E D S ι κ : Type} [Field E] [DivisionRing D] [Field S] [Algebra E D]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ]
  {s hX hY h active passive fixed : ℕ}

omit [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] in
private theorem activeSection_card_le (x : JoinPoint ι) :
    Fintype.card (Fin s × x.Index hX) ≤ 2 * hX * s := by
  have hc : Fintype.card (x.Index hX) = x.size hX :=
    (Fintype.card_congr (x.finIndex hX).symm).trans (Fintype.card_fin _)
  have hb : x.size hX ≤ 2 * hX := by cases x <;> simp only [JoinPoint.size] <;> omega
  simp only [Fintype.card_prod, Fintype.card_fin, hc]
  exact (Nat.mul_le_mul_left s hb).trans_eq (Nat.mul_comm _ _)

/-- The split model proves fullness after the first-list digit, and the fixed
second-list tuple carries it to every product table point. -/
theorem productXBit_fullness_of_split
    (ρ : D →+* Matrix (Fin h) (Fin h) S) (ψ : E →+* S)
    (hφ : ∀ a, ρ ((algebraMap E D) a) = Matrix.scalar (Fin h) (ψ a))
    (Z : κ → D) (hh : 0 < h)
    (hPassive : PreservesFullness ψ (optLetter fun l => ρ (Z l)) passive)
    (hPassiveSize : 2 * hX * s ≤ passive)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (bit : Option ι → Bool) (hs : 0 < s)
    (hActive : PreservesFullness (RingHom.id D)
        (fun l => (optLetter TX l).map (algebraMap E D)) active)
    (hActiveSplit : SplitPreservesFullness (splitGenericExtend (h := hX) (ι := ι) ρ)
      (splitGenericTuple (k := S) (h := hX) (ι := ι)) active)
    (hActiveSize : s + 1 ≤ active)
    (hFixed : PreservesFullness (RingHom.id E) (optLetter TY) fixed)
    (hFixedSize : 2 * hX * s ≤ fixed)
    (hOld : IsUnit (productLaurPencil C TX TY eX eY (.base, .base)))
    (p : JoinPoint ι × JoinPoint κ) :
    IsUnit (productLaurPencil (productXBitCoeffs bit C) TX TY eX eY p) := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  have hy : 0 < hY := Nat.zero_lt_of_lt eY.isLt
  let C₀ := passiveXCoeffs C (optLetter TX)
  let base : JoinPoint ι × JoinPoint κ := (.base, .base)
  let e₀ := Equiv.prodAssoc (Fin s) (Fin hX) (Fin hY)
  have hEval := hOld.map (Matrix.reindexRingEquiv (Laur E) e₀.symm)
  change IsUnit ((productLaurPencil C TX TY eX eY base).submatrix e₀ e₀) at hEval
  have hEval' : IsUnit (letterTensorLaur (RingHom.id E) C₀ (optLetter TY)) :=
    (congrArg IsUnit (letterTensorLaur_passiveXCoeffs C TX TY eX eY .base .base)).mp hEval
  have hOldGen := letterPencilLaur_isUnit_of_tensor (RingHom.id E) (optLetter TY) hy
    (fun _ _ _ _ => mul_comm _ _) C₀ hEval'
  have hOldSplit := (passiveSplit_evaluation_isUnit_iff ρ (algebraMap E D) ψ hφ Z hh hPassive
    (fun _ _ _ _ => mul_comm _ _)
        ((activeSection_card_le (s := s) (hX := hX) (JoinPoint.base : JoinPoint ι)).trans
      hPassiveSize) C₀).mpr hOldGen
  have hOld' : IsUnit (tensMat (activeXCoeffs C Z) (optLetter TX)) :=
    (congrArg IsUnit (evalDivisionPencil_passiveXCoeffs C (optLetter TX) rfl Z)).mp hOldSplit
  have hNew := fixedSplitOneDigit_isUnit ρ TX eX p.1 hs hActiveSize hActiveSplit hActive
    (activeXCoeffs C Z) bit hOld'
  rw [← activeXCoeffs_bit C Z bit, ← evalDivisionPencil_passiveXCoeffs
    (productXBitCoeffs bit C) (joinPointTuple TX eX p.1) (joinPointTuple_none TX eX p.1) Z] at hNew
  let C₁ := passiveXCoeffs (productXBitCoeffs bit C) (joinPointTuple TX eX p.1)
  have hNewGen := (passiveSplit_evaluation_isUnit_iff ρ (algebraMap E D) ψ hφ Z hh hPassive
    (fun _ _ _ _ => mul_comm _ _) ((activeSection_card_le p.1).trans hPassiveSize) C₁).mp hNew
  let f := p.2.finIndex hY
  let Y := fun l => (joinPointTuple TY eY p.2 l).submatrix f f
  have hNewProduct :=
      isUnit_letterTensorLaur_of_fullness (RingHom.id E) Y (fun _ _ _ _ => mul_comm _ _)
    (joinPointTuple_preservesFullness TY eY p.2 hFixed)
        ((activeSection_card_le p.1).trans hFixedSize) C₁ hNewGen
  let e := (Equiv.prodCongr (Equiv.refl (Fin s × p.1.Index hX)) f).trans
    (Equiv.prodAssoc (Fin s) (p.1.Index hX) (p.2.Index hY))
  have hSpec : IsUnit ((productLaurPencil (productXBitCoeffs bit C) TX TY eX eY p).submatrix e e) :=
    (congrArg IsUnit (letterTensorLaur_passiveXCoeffs (productXBitCoeffs bit C) TX TY eX eY p.1
        p.2)).mpr hNewProduct
  exact (isUnit_map_iff (Matrix.reindexRingEquiv (Laur E) e.symm) _).mp hSpec

end Counting.FixedJoin
