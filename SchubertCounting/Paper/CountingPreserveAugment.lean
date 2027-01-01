module

public import SchubertCounting.Paper.CountingPreserveOutput

/-! # The augmented pencil (proof of Proposition 7.48)

Adjoin the auxiliary variable `Z` with coefficient `η_c η_r`:
`N(𝖦, Z) = A(𝖦) + Z ⊗ η_c η_r` (`genEval_augment`). With
`𝒞 = (A(𝖦), Id ⊗ η_c; -(Z ⊗ η_r), Id)`:

* `schur_output`: `orddet 𝒞 = orddet A(𝖦) + orddet(Id + Z f(𝖦))`;
* `schur_augmented`: `orddet 𝒞 = orddet N(𝖦, Z)`;
* `augmented_same_order`: if `f(𝖦)` is integral, then `Id + Z f(𝖦)` is integral with
  reduction `Id + Z \overline{f(𝖦)}`, which is invertible (`isUnit_one_add_zGen`: grading the
  entries of `Z` by `π` sends it to an integral matrix with reduction `Id`); hence
  `orddet N(𝖦, Z) = orddet A(𝖦)`.

Here `A(𝖦)` lives over `𝔅(𝖦)((π))` and is embedded in `𝔅(𝖦, Z)((π))` by `fracIncl`.
-/

@[expose] public section

namespace Counting.Preserve

open Matrix Module SkewFields CentralMultivar FixedJoin

noncomputable section

variable {R : Type*} [DivisionRing R] {m a H : ℕ}

variable (R m H) in
/-- The generic matrix `Z` of size `H`, the last of the `m + 1` generic matrices. -/
def zGen : Matrix (Fin H) (Fin H) (Frac R (FoldedPassiveVar (m + 1) H)) :=
  scalarCentralTuple R (m + 1) H (some (Fin.last m))

private theorem commute_C_mapL {E S : Type*} [DivisionRing E] [DivisionRing S] (φ : E →+* S)
    (z : S) (hz : ∀ e, Commute z (φ e)) (f : Laur E) : Commute (MNSeries.C z) (mapL φ f) :=
  laur_ext fun j => by
    rw [coeffL_C_mul, coeffL_mul_C, coeffL_mapL]
    exact hz _

/-- **The augmented pencil**: `N(𝖦, Z) = A(𝖦) + Z ⊗ η_c η_r`, written with the repeated column
and row. -/
theorem genEval_augment (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R))
    (ηr ηc : Fin a → Laur R) :
    genEval (snocPencil A (vecMulVec ηc ηr)) H = genEval (snocPencil A 0) H +
      repeatCol (mapL foldedFractionConst ∘ ηc) * (zGen R m H).map MNSeries.C *
        repeatRow (mapL foldedFractionConst ∘ ηr) := by
  refine Matrix.ext fun ⟨k, i⟩ ⟨l, j⟩ => ?_
  simp only [genEval, letterTensorLaur, divisionPencilTensor, Fintype.sum_option,
    Fin.sum_univ_castSucc, snocPencil_none, snocPencil_castSucc, snocPencil_last,
    Matrix.add_apply, Matrix.zero_apply, map_zero, zero_mul, add_zero, Matrix.map_apply]
  rw [add_assoc]
  congr 1
  simp only [Matrix.mul_apply, repeatCol, repeatRow, Matrix.of_apply, Matrix.map_apply,
    Function.comp_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, vecMulVec_apply, map_mul, zGen]
  rw [mul_assoc, mul_assoc, (commute_C_mapL foldedFractionConst _
    (fun e => scalarCentralTuple_comm (some (Fin.last m)) i j e) (ηr l)).eq]

section Schur

variable {S : Type*} [DivisionRing S] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ]

/-- **The Schur complement of `A(𝖦)` in `𝒞`:**
`orddet 𝒞 = orddet A(𝖦) + orddet(Id + (Z ⊗ η_r) A(𝖦)⁻¹ (Id ⊗ η_c))`. -/
theorem schur_output {X : Matrix ι ι (Laur S)} {d : ℤ} (hX : IsOrdDet X d)
    (rC : Matrix ι κ (Laur S)) (Zr : Matrix κ ι (Laur S)) :
    detOrder (fromBlocks X rC (-Zr) 1) = d + detOrder (1 + Zr * Ring.inverse X * rC) := by
  obtain ⟨u, hu⟩ := hX.isUnit
  subst hu
  rw [detOrder_schur u hX, Ring.inverse_unit, Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add]

/-- **The Schur complement of the lower right identity block in `𝒞`:**
`orddet 𝒞 = orddet(A(𝖦) + (Id ⊗ η_c)(Z ⊗ η_r)) = orddet N(𝖦, Z)`. -/
theorem schur_augmented (X : Matrix ι ι (Laur S)) (rC : Matrix ι κ (Laur S))
    (Zr : Matrix κ ι (Laur S)) :
    detOrder (fromBlocks X rC (-Zr) 1) = detOrder (X + rC * Zr) := by
  have hswap : (fromBlocks X rC (-Zr) 1).submatrix (Equiv.sumComm κ ι) (Equiv.sumComm κ ι) =
      fromBlocks 1 (-Zr) rC X := by
    ext (i | i) (j | j) <;> rfl
  have h := detOrder_schur (1 : (Matrix κ κ (Laur S))ˣ)
    (isIntUnit_one.isOrdDet : IsOrdDet ((1 : (Matrix κ κ (Laur S))ˣ) : Matrix κ κ (Laur S)) 0)
    (-Zr) rC X
  simp only [Units.val_one, inv_one, Matrix.mul_one, Matrix.mul_neg, sub_neg_eq_add,
    WithTop.coe_zero, zero_add] at h
  rw [← detOrder_submatrix_equiv _ (Equiv.sumComm κ ι), hswap, h]

end Schur

section Grade

variable (R m H) in
/-- The degree in the entries of `Z`. -/
def zWeight : (FoldedPassiveVar (m + 1) H →₀ ℕ) →+ ℤ :=
  Finsupp.liftAddHom fun v => if v.1 = Fin.last m then Nat.castAddMonoidHom ℤ else 0

private theorem zWeight_incl (e : FoldedPassiveVar m H →₀ ℕ) :
    zWeight m H (Finsupp.mapDomain (varIncl m H) e) = 0 := by
  induction e using Finsupp.induction with
  | zero => simp
  | single_add v k e _ _ ih =>
    rw [Finsupp.mapDomain_add, map_add, ih, add_zero, Finsupp.mapDomain_single]
    simp [zWeight, varIncl, Fin.castSucc_ne_last]

private theorem zWeight_var (i j : Fin H) :
    zWeight m H (Finsupp.single (Fin.last m, i, j) 1) = 1 := by
  simp [zWeight]

private theorem grade_incl (y : Frac R (FoldedPassiveVar m H)) :
    OrderPrice.weightedCentralFraction (zWeight m H) (fracIncl R m H y) =
      MNSeries.C (fracIncl R m H y) := by
  have h := foldedFraction_hom_ext
    ((OrderPrice.weightedCentralFraction (zWeight m H)).comp (fracIncl R m H))
    ((MNSeries.C).comp (fracIncl R m H)) fun p => by
      simp only [RingHom.comp_apply, fracIncl, lift_ofPoly,
        OrderPrice.weightedCentralFraction_ofPoly]
      induction p using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | single e x =>
        simp only [polyIncl, AddMonoidAlgebra.mapDomainRingHom_apply,
          AddMonoidAlgebra.mapDomain_single, Finsupp.mapDomain.addMonoidHom_apply,
          OrderPrice.weightedCentralPolynomial_single, zWeight_incl, ofAdd_zero, MNSeries.C_apply]
  exact congrArg (fun f => f y) h

private theorem grade_zGen (i j : Fin H) :
    OrderPrice.weightedCentralFraction (zWeight m H) (zGen R m H i j) =
      piPow 1 * MNSeries.C (zGen R m H i j) := by
  have h := OrderPrice.weightedCentralFraction_monomial (D := R) (zWeight m H)
    (Finsupp.single (Fin.last m, i, j) 1)
  rw [zWeight_var] at h
  exact h

/-- `Id + Z F` is invertible for every matrix `F` over `𝔅(𝖦)`: setting `Z = 0` gives `Id`. -/
theorem isUnit_one_add_zGen (F : Matrix (Fin H) (Fin H) (Frac R (FoldedPassiveVar m H))) :
    IsUnit (1 + zGen R m H * F.map (fracIncl R m H)) := by
  let Φ := OrderPrice.weightedCentralFraction (D := R) (zWeight m H)
  have hentry (x y : Fin H) : ((1 + zGen R m H * F.map (fracIncl R m H)).map Φ) x y =
      (1 : Matrix (Fin H) (Fin H) (Laur _)) x y + ∑ l, piPow 1 *
        MNSeries.C (zGen R m H x l * fracIncl R m H (F l y)) := by
    simp only [Φ, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_add, map_sum, map_mul,
      grade_zGen, grade_incl, mul_assoc]
    congr 1
    · by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]
  have hInt : IsIntMat ((1 + zGen R m H * F.map (fracIncl R m H)).map Φ) := fun x y => by
    rw [hentry]
    exact isIntL_add (isIntMat_one x y) (isIntL_sum _ fun l _ =>
      isIntL_mul (fun j hj => by rw [coeffL_piPow, ite_eq_right_iff.mpr (by omega)]) (isIntL_C _))
  have hRed : redMat ((1 + zGen R m H * F.map (fracIncl R m H)).map Φ) = 1 := by
    refine Matrix.ext fun x y => ?_
    rw [redMat, Matrix.map_apply, hentry, redL_add, redL_sum]
    have h0 : ∀ l, redL (piPow 1 * MNSeries.C (zGen R m H x l * fracIncl R m H (F l y))) = 0 :=
      fun l => by rw [redL, coeffL_piPow_mul, coeffL_C, ite_eq_right_iff.mpr (by omega)]
    simp only [h0, Finset.sum_const_zero, add_zero]
    by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy, redL, coeffL_zero, coeffL_one]
  have hu := (isIntUnit_of_isUnit_redMat hInt (by rw [hRed]; exact isUnit_one)).isOrdDet.isUnit
  exact (SkewFields.isUnit_map_iff Φ _).mp hu

end Grade

/-- **The augmented pencil keeps the order.** If `f(𝖦)` is integral, the augmented pencil has the
same determinant order: `orddet N(𝖦, Z) = orddet A(𝖦)`. -/
theorem augmented_same_order (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R))
    (ηr ηc : Fin a → Laur R) {d : ℤ} (hd : IsOrdDet (genEval (snocPencil A 0) H) d)
    {f : Matrix (Fin H) (Fin H) (Laur (Frac R (FoldedPassiveVar m H)))} (hf : IsIntMat f)
    (hfo : outMat (genEval (snocPencil A 0) H) (mapL foldedFractionConst ∘ ηr)
      (mapL foldedFractionConst ∘ ηc) = f.map (mapL (fracIncl R m H))) :
    IsOrdDet (genEval (snocPencil A (vecMulVec ηc ηr)) H) d := by
  let φ : R →+* Frac R (FoldedPassiveVar (m + 1) H) := foldedFractionConst
  let Zc : Matrix (Fin H) (Fin H) (Laur (Frac R (FoldedPassiveVar (m + 1) H))) :=
    (zGen R m H).map MNSeries.C
  let rC : Matrix (Fin a × Fin H) (Fin H) (Laur (Frac R (FoldedPassiveVar (m + 1) H))) :=
    repeatCol (mapL φ ∘ ηc)
  let rR : Matrix (Fin H) (Fin a × Fin H) (Laur (Frac R (FoldedPassiveVar (m + 1) H))) :=
    repeatRow (mapL φ ∘ ηr)
  have hZ : IsIntMat Zc := fun x y => isIntL_C _
  have hf' : IsIntMat (f.map (mapL (fracIncl R m H))) := fun x y => isIntL_mapL (hf x y)
  have hprod : Zc * rR * Ring.inverse (genEval (snocPencil A 0) H) * rC =
      Zc * f.map (mapL (fracIncl R m H)) := by
    rw [← hfo, outMat]
    simp only [Matrix.mul_assoc]
    rfl
  have h1 : IsOrdDet (1 + Zc * f.map (mapL (fracIncl R m H))) 0 := by
    refine isOrdDet_zero_of_red (fun x y => isIntL_add (isIntMat_one x y)
      (isIntMat_mul hZ hf' x y)) ?_
    have hr : redMat (1 + Zc * f.map (mapL (fracIncl R m H))) =
        1 + zGen R m H * (redMat f).map (fracIncl R m H) := by
      refine Matrix.ext fun x y => ?_
      rw [redMat, Matrix.map_apply, Matrix.add_apply, redL_add, Matrix.add_apply]
      congr 1
      · by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy, redL, coeffL_zero, coeffL_one]
      · have := congrFun (congrFun (redMat_mul hZ hf') x) y
        rw [redMat, Matrix.map_apply] at this
        rw [this]
        simp only [Matrix.mul_apply, redMat, Matrix.map_apply, Zc, redL_C, redL_mapL]
    rw [hr]
    exact isUnit_one_add_zGen _
  have hC := schur_output hd rC (Zc * rR)
  rw [hprod, detOrder_eq_finite h1, schur_augmented, ← Matrix.mul_assoc rC] at hC
  have hN : genEval (snocPencil A (vecMulVec ηc ηr)) H =
      genEval (snocPencil A 0) H + rC * Zc * rR := genEval_augment A ηr ηc
  rw [← hN] at hC
  have hu : IsUnit (genEval (snocPencil A (vecMulVec ηc ηr)) H) := by
    by_contra hn
    rw [detOrder_eq_top_iff.mpr hn] at hC
    simp at hC
  obtain ⟨d', hd'⟩ := exists_isOrdDet hu
  rw [detOrder_eq_finite hd'] at hC
  have : d' = d := by
    have := hC
    norm_cast at this
    omega
  rwa [this] at hd'

end

end Counting.Preserve
