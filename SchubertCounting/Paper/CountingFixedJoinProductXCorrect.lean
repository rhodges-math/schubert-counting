module

public import SchubertCounting.Paper.CountingFixedJoinProductXIntegral
public import SchubertCounting.Paper.CountingFixedJoinProductXUnits

/-! # The exact first-list update from fullness in the passive models -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E D S ι κ : Type} [Field E] [DecidableEq E] [DivisionRing D] [Field S] [Algebra E D]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ]
  {s hX hY h active bound fixed N : ℕ}

omit [DecidableEq E] [WellFoundedLT ι] [WellFoundedLT κ] in
private theorem activeProductSection_isUnit
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint ι) (y : JoinPoint κ)
    (h : IsUnit (productLaurPencil C TX TY eX eY (x, y))) :
    IsUnit (tensMat (productYCoeffs (swapProductCoeffs C) TY eY y) (joinPointTuple TX eX x)) := by
  let e := Equiv.prodCongr (Equiv.refl (Fin s)) (productSwapIndex (hX := hX) (hY := hY) x y)
  have hSwap := h.map (Matrix.reindexRingEquiv (Laur E) e.symm)
  change IsUnit ((productLaurPencil C TX TY eX eY (x, y)).submatrix e e) at hSwap
  rw [productLaurPencil_swap] at hSwap
  rw [← productYCoeffs_eval]
  exact hSwap.map (Matrix.reindexRingEquiv (Laur E) (productYSectionIndex y x).symm)

omit [DecidableEq E] [WellFoundedLT ι] in
private theorem activeBase_isUnit_of_product
    (ρ : D →+* Matrix (Fin h) (Fin h) S) (ψ : E →+* S)
    (hφ : ∀ a, ρ ((algebraMap E D) a) = Matrix.scalar (Fin h) (ψ a))
    (Y : κ → D) (hh : 0 < h) (hFull : PreservesFullness ψ (optLetter fun l => ρ (Y l)) bound)
    (hSize : hX * s ≤ bound)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY)
    (hOld : IsUnit (productLaurPencil C TX TY eX eY (.base, .base))) :
    IsUnit (tensMat (activeXCoeffs C Y) (optLetter TX)) := by
  let C₀ := passiveXCoeffs C (optLetter TX)
  let e₀ := Equiv.prodAssoc (Fin s) (Fin hX) (Fin hY)
  have hEval := hOld.map (Matrix.reindexRingEquiv (Laur E) e₀.symm)
  change IsUnit ((productLaurPencil C TX TY eX eY (.base, .base)).submatrix e₀ e₀) at hEval
  have hEval' : IsUnit (letterTensorLaur (RingHom.id E) C₀ (optLetter TY)) :=
    (congrArg IsUnit (letterTensorLaur_passiveXCoeffs C TX TY eX eY .base .base)).mp hEval
  have hOldGen := letterPencilLaur_isUnit_of_tensor (RingHom.id E) (optLetter TY)
    (Nat.zero_lt_of_lt eY.isLt) (fun _ _ _ _ => mul_comm _ _) C₀ hEval'
  have hsz : Fintype.card (Fin s × Fin hX) ≤ bound := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm s] using hSize
  have hOldSplit := (passiveSplit_evaluation_isUnit_iff ρ (algebraMap E D) ψ hφ Y hh hFull
    (fun _ _ _ _ => mul_comm _ _) hsz C₀).mpr hOldGen
  exact (congrArg IsUnit (evalDivisionPencil_passiveXCoeffs C (optLetter TX) rfl Y)).mp hOldSplit

omit [DecidableEq E] in
/-- The split model gives exact first-list readbacks, including solvability. -/
theorem productXReadbacks_of_splitFullness
    (ρ : D →+* Matrix (Fin h) (Fin h) S) (ψ : E →+* S)
    (hφ : ∀ a, ρ ((algebraMap E D) a) = Matrix.scalar (Fin h) (ψ a))
    (Y : κ → D) (hh : 0 < h)
    (hPassive : PreservesFullness ψ (optLetter fun l => ρ (Y l)) bound)
    (hPassSize : 7 * hX * s + 1 ≤ bound)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → Laur E) (bit : Option ι → Bool) (b : ℕ)
    (hs : 0 < s) (hBudget : s ≤ b)
    (hActive : PreservesFullness (RingHom.id D)
        (fun l => (optLetter TX l).map (algebraMap E D)) active)
    (hActiveSplit : SplitPreservesFullness (splitGenericExtend (h := hX) (ι := ι) ρ)
      (splitGenericTuple (k := S) (h := hX) (ι := ι)) active)
    (hActiveSize : s + 1 ≤ active)
    (hFixed : PreservesFullness (RingHom.id E) (optLetter TY) fixed)
    (hFixedSize : 4 * hX * s ≤ fixed)
    (hOld : ∀ p, IsUnit (productLaurPencil C TX TY eX eY p))
    (hInt : ∀ p, IsIntMat (productLaurOutput C TX TY eX eY u v p)) :
    (∀ p, IsUnit (productLaurPencil (productXBitCoeffs bit C) TX TY eX eY p)) ∧
      (∀ p, FixedJoinReadback
      (xJoinWindows (productLaurentWindows N (productLaurOutput C TX TY eX eY u v)) p.2) eX b bit
      (passiveLift (joinPointTuple TX eX p.1))
      (Matrix.of fun a c => Matrix.of fun i j => truncColumns N
        (piScale (2 * (b : ℤ)) (productLaurOutput (productXBitCoeffs bit C) TX TY eX eY u v p))
          ((a.1, i), a.2) (c, j))) := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  have hPassBase : hX * s ≤ bound := by
    simp only [Nat.mul_assoc] at hPassSize
    omega
  have hPassSize' : 2 * hX * s ≤ bound := by
    simp only [Nat.mul_assoc] at hPassSize ⊢
    omega
  have hFixedSize' : 2 * hX * s ≤ fixed := by
    simp only [Nat.mul_assoc] at hFixedSize ⊢
    omega
  have hJc := activeBase_isUnit_of_product ρ ψ hφ Y hh hPassive hPassBase C TX TY eX eY
      (hOld (.base, .base))
  have hAc (x : JoinPoint ι) : IsUnit (tensMat (activeXCoeffs (productXBitCoeffs bit C) Y)
      (joinPointTuple TX eX x)) := by
    rw [activeXCoeffs_bit]
    exact fixedSplitOneDigit_isUnit ρ TX eX x hs hActiveSize hActiveSplit hActive
        (activeXCoeffs C Y) bit hJc
  have hNew := productXBit_fullness_of_split ρ ψ hφ Y hh hPassive hPassSize' C TX TY eX eY bit hs
    hActive hActiveSplit hActiveSize hFixed hFixedSize' (hOld (.base, .base))
  have hJ (y : JoinPoint κ) :
      IsUnit (tensMat (productYCoeffs (swapProductCoeffs C) TY eY y) (optLetter TX)) :=
    activeProductSection_isUnit C TX TY eX eY .base y (hOld (.base, y))
  have hA (p : JoinPoint ι × JoinPoint κ) : IsUnit (tensMat (fun l => piScale ((bit l).toNat : ℤ)
      (productYCoeffs (swapProductCoeffs C) TY eY p.2 l)) (joinPointTuple TX eX p.1)) := by
    have he := activeProductSection_isUnit (productXBitCoeffs bit C) TX TY eX eY p.1 p.2 (hNew p)
    rwa [swapProductCoeffs_productXBitCoeffs, productYCoeffs_bit] at he
  let J := fun y => (hJ y).unit
  let A := fun p => (hA p).unit
  refine ⟨hNew, productXReadbacks_of_integralFactors C TX TY eX eY u v bit b J A
    (fun y => (hJ y).unit_spec) (fun p => (hA p).unit_spec) hOld hNew hInt ?_⟩
  intro p
  let Jc := hJc.unit
  let Ac := (hAc p.1).unit
  have hAc' : Ac.val = tensMat (fun i => piScale ((bit i).toNat : ℤ) (activeXCoeffs C Y i))
      (joinPointTuple TX eX p.1) :=
    (hAc p.1).unit_spec.trans
        (congrArg (fun D => tensMat D (joinPointTuple TX eX p.1)) (activeXCoeffs_bit C Y bit))
  obtain ⟨hR, hL⟩ :=
      fixedSplitOneDigit_comparisons ρ TX eX p.1 hs hActiveSize b hBudget hActiveSplit
    hActive (activeXCoeffs C Y) bit Jc Ac hJc.unit_spec hAc' (mapL (algebraMap E D) ∘ u)
    (mapL (algebraMap E D) ∘ v)
  exact productX_integralFactors ρ ψ hφ Y hh hPassive hPassSize C TX TY eX eY p.1 p.2 u v bit b
    hFixed hFixedSize Jc Ac hJc.unit_spec (hAc p.1).unit_spec hR hL
    (J p.2) (A p) (hJ p.2).unit_spec (hA p).unit_spec

/-- Fullness of the fixed active tuple over the passive division ring and of
the two passive models suffices for exact first-list windows. -/
theorem updateXTables_of_splitFullness
    (ρ : D →+* Matrix (Fin h) (Fin h) S) (ψ : E →+* S)
    (hφ : ∀ a, ρ ((algebraMap E D) a) = Matrix.scalar (Fin h) (ψ a))
    (Y : κ → D) (hh : 0 < h)
    (hPassive : PreservesFullness ψ (optLetter fun l => ρ (Y l)) bound)
    (hPassSize : 7 * hX * s + 1 ≤ bound)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → Laur E) (bit : Option ι → Bool) (b : ℕ)
    (hs : 0 < s) (hBudget : s ≤ b)
    (hActive : PreservesFullness (RingHom.id D)
        (fun l => (optLetter TX l).map (algebraMap E D)) active)
    (hActiveSplit : SplitPreservesFullness (splitGenericExtend (h := hX) (ι := ι) ρ)
      (splitGenericTuple (k := S) (h := hX) (ι := ι)) active)
    (hActiveSize : s + 1 ≤ active)
    (hFixed : PreservesFullness (RingHom.id E) (optLetter TY) fixed)
    (hFixedSize : 4 * hX * s ≤ fixed)
    (hOld : ∀ p, IsUnit (productLaurPencil C TX TY eX eY p))
    (hInt : ∀ p, IsIntMat (productLaurOutput C TX TY eX eY u v p)) :
    (∀ p, IsUnit (productLaurPencil (productXBitCoeffs bit C) TX TY eX eY p)) ∧
      updateXTables TX eX b bit (productLaurentWindows N (productLaurOutput C TX TY eX eY u v)) =
        productLaurentWindows N
          (fun p => piScale (2 * (b : ℤ))
              (productLaurOutput (productXBitCoeffs bit C) TX TY eX eY u v p)) := by
  obtain ⟨hUnit, hRead⟩ :=
      productXReadbacks_of_splitFullness (N := N) ρ ψ hφ Y hh hPassive hPassSize
    C TX TY eX eY u v bit b hs hBudget hActive hActiveSplit hActiveSize hFixed hFixedSize hOld hInt
  exact ⟨hUnit, updateXTables_eq _ _ _ _ _ _ hRead⟩

end Counting.FixedJoin
