module

public import SchubertCounting.Paper.CountingFixedJoinProductPassiveOutput
public import SchubertCounting.Paper.CountingFixedJoinWitnessIntegralityIff
public import SchubertCounting.Paper.CountingFixedJoinProductWitnessReindex
public import SchubertCounting.Paper.CountingFixedJoinWitnessEvaluation
public import SchubertCounting.Paper.CountingFixedJoinProductYOrder

/-! # Comparing the product output with its passive division-ring realization -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E D S ι κ : Type} [Field E] [DivisionRing D] [Field S] [Algebra E D]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ]
  {s hX hY h bound fixed : ℕ}

/-- When the two passive models preserve fullness through scalar borders, the
product output is integral exactly when its active division-ring output is integral. -/
theorem productOutput_integral_iff
    (ρ : D →+* Matrix (Fin h) (Fin h) S) (ψ : E →+* S)
    (hφ : ∀ a, ρ ((algebraMap E D) a) = Matrix.scalar (Fin h) (ψ a))
    (Y : κ → D) (hh : 0 < h)
    (hPassive : PreservesFullness ψ (optLetter fun l => ρ (Y l)) bound)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint ι) (y : JoinPoint κ)
    (u v : Fin s → Laur E)
    (hFixed : PreservesFullness (RingHom.id E) (optLetter TY) fixed)
    (hPassSize : Fintype.card (Fin s × x.Index hX) + 1 ≤ bound)
    (hFixedSize : Fintype.card (Fin s × x.Index hX) + 1 ≤ fixed)
    (A : (Matrix (Fin s × x.Index hX) (Fin s × x.Index hX) (Laur D))ˣ)
    (hA : A.val = tensMat (activeXCoeffs C Y) (joinPointTuple TX eX x)) :
    IsIntMat (repeatRow (mapL (algebraMap E D) ∘ u) * (A⁻¹).val *
        repeatCol (mapL (algebraMap E D) ∘ v)) ↔
      IsIntMat (productLaurOutput C TX TY eX eY u v (x, y)) := by
  let C₀ := passiveXCoeffs C (joinPointTuple TX eX x)
  let f := y.finIndex hY
  let F := Equiv.prodCongr (Equiv.refl (x.Index hX)) f
  let e := (Equiv.prodCongr (Equiv.refl (Fin s × x.Index hX)) f).trans
    (Equiv.prodAssoc (Fin s) (x.Index hX) (y.Index hY))
  let Z := fun l => (joinPointTuple TY eY y l).submatrix f f
  have hA₀ : A.val = evalDivisionPencil (mapL (algebraMap E D)) C₀ (fun l => MNSeries.C (Y l)) :=
    hA.trans (evalDivisionPencil_passiveXCoeffs C (joinPointTuple TX eX x)
      (joinPointTuple_none TX eX x) Y).symm
  have hZ0 : Z none = 1 := by
    change (joinPointTuple TY eY y none).submatrix f f = 1
    rw [joinPointTuple_none, Matrix.submatrix_one_equiv]
  have hZ (l : Option κ) (a b : Fin (y.size hY)) (z : E) : Commute (Z l a b) ((RingHom.id E) z) :=
    mul_comm _ _
  have hSplit : IsUnit
      (evalDivisionPencil (mapL (algebraMap E D)) C₀ (fun l => MNSeries.C (Y l))) :=
    hA₀ ▸ A.isUnit
  have hGen := (passiveSplit_evaluation_isUnit_iff ρ (algebraMap E D) ψ hφ Y hh hPassive
    (fun _ _ _ _ => mul_comm _ _)
        (by omega : Fintype.card (Fin s × x.Index hX) ≤ bound) C₀).mp hSplit
  have hFixed' : PreservesFullness (RingHom.id E) Z fixed :=
    joinPointTuple_preservesFullness TY eY y hFixed
  obtain ⟨B, hB⟩ := isUnit_letterTensorLaur_of_fullness (RingHom.id E) Z hZ
    hFixed' (by omega : Fintype.card (Fin s × x.Index hX) ≤ fixed) C₀ hGen
  have hPencil := letterTensorLaur_passiveXCoeffs C TX TY eX eY x y
  have hEval : IsUnit ((productLaurPencil C TX TY eX eY (x, y)).submatrix e e) := by
    rw [hPencil, ← hB]
    exact B.isUnit
  have hProd : IsUnit (productLaurPencil C TX TY eX eY (x, y)) :=
    (isUnit_map_iff (Matrix.reindexRingEquiv (Laur E) e.symm)
        (productLaurPencil C TX TY eX eY (x, y))).mp hEval
  have he := integralOutput_iff_split_and_fixed ρ (algebraMap E D) ψ hφ Y hh hPassive hPassSize
    (RingHom.id E) Z hZ0 (by
      have hy : 0 < hY := Nat.zero_lt_of_lt eY.isLt
      cases y <;> simp only [JoinPoint.size] <;> omega) hZ hFixed' hFixedSize C₀
    (repeatRow u) (repeatCol v) A hA₀ B hB
  rw [repeatRow_map, repeatCol_map, matrix_mapL_id, matrix_mapL_id,
    productLaurOutput_passiveTensor C TX TY eX eY x y u v B hB hProd] at he
  apply he.trans
  constructor
  · intro h i j a ha
    have hz := h (F.symm i) (F.symm j) a ha
    change coeffL (productLaurOutput C TX TY eX eY u v (x, y) (F (F.symm i))
        (F (F.symm j))) a = 0 at hz
    simpa only [Equiv.apply_symm_apply] using hz
  · exact fun h i j => h (F i) (F j)

end Counting.FixedJoin
