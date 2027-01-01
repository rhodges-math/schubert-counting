module

public import SchubertCounting.Paper.CountingFixedJoinWitnessSpecialize
public import SchubertCounting.Paper.CountingFixedJoinWitnessFullness

/-! # Integrality agrees between the split passive model and the final tuple -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E D S T ι m p q : Type} [Field E] [DivisionRing D] [Field S] [DivisionRing T]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype m] [DecidableEq m]
  {h d bound fixed : ℕ}

/-- An injective coefficient representation reflects integrality from the
flattened matrix. -/
theorem isIntMat_of_laurRegularFlat {a b : Type*}
    (ρ : D →+* Matrix (Fin h) (Fin h) S) (hh : 0 < h) (M : Matrix a b (Laur D))
    (hM : IsIntMat (laurRegularFlat ρ M)) : IsIntMat M := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  intro i j d hd
  apply ρ.injective
  rw [map_zero]
  refine Matrix.ext fun u v => ?_
  rw [← coeff_laurRegularFlat ρ M (i, u) (j, v) d]
  exact hM (i, u) (j, v) d hd

/-- If both passive models preserve fullness through the scalar borders, the
integrality of a rectangular affine output is equivalent in the two models. -/
theorem integralOutput_iff_split_and_fixed
    (ρ : D →+* Matrix (Fin h) (Fin h) S)
    (φ : E →+* D) (ψ : E →+* S) (hφ : ∀ x, ρ (φ x) = Matrix.scalar (Fin h) (ψ x))
    (Y : ι → D) (hh : 0 < h) (hFull : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) bound)
    (hm : Fintype.card m + 1 ≤ bound)
    (τ : E →+* T) (Z : Option ι → Matrix (Fin d) (Fin d) T) (hZ0 : Z none = 1) (hd : 0 < d)
    (hZ : ∀ l a b c, Commute (Z l a b) (τ c)) (hFixed : PreservesFullness τ Z fixed)
    (hm' : Fintype.card m + 1 ≤ fixed)
    (C : Option ι → Matrix m m (Laur E)) (U : Matrix p m (Laur E)) (V : Matrix m q (Laur E))
    (A : (Matrix m m (Laur D))ˣ)
    (hA : A.val = evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l)))
    (B : (Matrix (m × Fin d) (m × Fin d) (Laur T))ˣ) (hB : B.val = letterTensorLaur τ C Z) :
    IsIntMat (U.map (mapL φ) * (A⁻¹).val * V.map (mapL φ)) ↔
      IsIntMat (rankKronR (h := d) (U.map (mapL τ)) * (B⁻¹).val *
          rankKronR (h := d) (V.map (mapL τ))) := by
  constructor
  · intro h
    obtain ⟨P, hP, hInt⟩ := specializeIntegralWitness ρ φ ψ hφ Y hh hFull hm τ Z hZ0 hZ hFixed
      (by omega) C U V A hA h
    have hp : P = B := Units.ext (hP.trans hB.symm)
    exact hp ▸ hInt
  · intro hBInt
    let Y' := optLetter (fun l => ρ (Y l))
    let P := laurRegularFlatUnit ρ A
    have hY' (l : Option ι) (a b : Fin h) (c : E) : Commute (Y' l a b) (ψ c) := mul_comm _ _
    have hP : P.val = letterTensorLaur ψ C Y' := by
      change laurRegularFlat ρ A.val = _
      rw [hA, laurRegularFlat_evalDivisionPencil ρ φ ψ hφ]
    have hGen := letterPencilLaur_isUnit_of_tensor τ Z hd hZ C (hB ▸ B.isUnit)
    obtain ⟨J, hJ⟩ := hGen
    have hInt := isIntMat_of_intMat_fixedTuple_output τ Z hZ0 hd hZ hFixed hm' C U V J hJ B hB hBInt
    have hSplit := isIntMat_fixedTuple_output ψ Y' rfl hY' hFull (by omega) C U V J hJ P hP hInt
    apply isIntMat_of_laurRegularFlat ρ hh
    rw [laurRegularFlat_mul, laurRegularFlat_mul, laurRegularFlat_mapL_scalar ρ φ ψ hφ,
      laurRegularFlat_mapL_scalar ρ φ ψ hφ]
    exact hSplit

end Counting.FixedJoin
