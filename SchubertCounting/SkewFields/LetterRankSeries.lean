module

public import SchubertCounting.SkewFields.LetterRank
public import SchubertCounting.SkewFields.Constants
public import SchubertCounting.SkewFields.FreeExtension

/-! # Final-letter deletion in Malcev–Neumann series

A free-group projection with trivial kernel gives the usual word coefficients
and deletion operations over any coefficient division ring. The rank formula
then applies to the ambient group series and to its rational division subring.
-/

@[expose] public section

namespace SkewFields

noncomputable section

variable {E ι G : Type*} [DivisionRing E] [DecidableEq ι]
  [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

/-- Final-letter deletion, as an additive map of Malcev–Neumann series. -/
def seriesLetterDel (P : FreeProj ι G) (i : ι) : MNSeries G E →+ MNSeries G E where
  toFun := deleteLast P (i, true)
  map_zero' := by
    apply MNSeries.ext
    funext g
    rw [coeff_deleteLast]
    split_ifs <;> rfl
  map_add' f h := by
    apply MNSeries.ext
    funext g
    rw [MNSeries.coeff_add, coeff_deleteLast, coeff_deleteLast, coeff_deleteLast]
    split_ifs
    · exact (add_zero 0).symm
    · rfl

/-- A series projected onto its empty word is the constant series of that coefficient. -/
theorem restrictFree_const (P : FreeProj ι G) (hP : Function.Injective P.π) (f : MNSeries G E) :
    restrictFree P 1 f = MNSeries.C (f.coeff 1) := by
  apply MNSeries.ext
  funext g
  rw [coeff_restrictFree, MNSeries.C_apply, MNSeries.coeff_single]
  have hg : P.π g = 1 ↔ g = 1 := by
    rw [← P.π.map_one]
    exact hP.eq_iff
  by_cases h : g = 1
  · subst g
    simp
  · rw [ite_eq_right (fun h0 => h (hg.mp h0)), ite_eq_right h]

/-- The word operations for the ordinary Malcev–Neumann expansion. -/
def LetterCoefficients.series (P : FreeProj ι G) (hP : Function.Injective P.π) :
    LetterCoefficients (MNSeries.C (G := G) (R := E)) P MNSeries.of where
  coeff := MNSeries.coeffHom
  del := seriesLetterDel P
  ext h := MNSeries.ext (funext h)
  coeff_left g c f := by
    change (MNSeries.C c * f).coeff g = c * f.coeff g
    rw [MNSeries.C_apply, MNSeries.coeff_single_mul, inv_one, one_mul]
  coeff_word g h f := MNSeries.coeff_mul_of f h g
  coeff_del _ _ _ := rfl
  del_left i c f := by
    apply MNSeries.ext
    funext g
    change (deleteLast P (i, true) (MNSeries.C c * f)).coeff g =
      (MNSeries.C c * deleteLast P (i, true) f).coeff g
    simp only [MNSeries.C_apply, MNSeries.coeff_single_mul, inv_one, one_mul,
      coeff_deleteLast]
    split_ifs <;> simp
  del_letter i j f := by
    have h := deleteLast_letter_mul P (i, true) (j, true) f
    have hn : (j, true) ≠ letterInv (i, true) := by simp [letterInv]
    rw [ite_eq_right hn, sub_zero, restrictFree_const P hP] at h
    simp only [Prod.mk.injEq, and_true] at h
    change deleteLast P (i, true) (MNSeries.of (P.letter (j, true)) * f) =
      MNSeries.of (P.letter (j, true)) * deleteLast P (i, true) f +
        if j = i then MNSeries.C (f.coeff 1) else 0
    rw [← h, add_sub_cancel]
  commute i c := by
    change MNSeries.of (P.letter (i, true)) * MNSeries.C c =
      MNSeries.C c * MNSeries.of (P.letter (i, true))
    rw [MNSeries.of_apply, MNSeries.C_apply, MNSeries.single_mul_single,
      MNSeries.single_mul_single, mul_one, one_mul, one_mul, mul_one]

variable [LinearOrder ι] [WellFoundedLT ι]

/-- The free-letter operations at a prescribed Magnus cost order. -/
def LetterCoefficients.costSeries (a : ι → ℤ) :
    LetterCoefficients (MNSeries.C (G := CostGroup ι a) (R := E)) (costProj a) MNSeries.of :=
  LetterCoefficients.series (costProj a) CostGroup.toFreeGroup.injective

variable {m n : Type*} [Fintype ι] [Fintype m] [Fintype n]

/-- The affine rank formula over group series with division-ring coefficients. -/
theorem letterNullity_series (a : ι → ℤ) (C : Option ι → Matrix m n E) :
    IsGreatest {d : ℤ | ∃ U : Submodule Eᵐᵒᵖ (n → E),
      d = Module.finrank Eᵐᵒᵖ U - Module.finrank Eᵐᵒᵖ (divisionPencilImage C U)}
      (rightNullity ((LetterCoefficients.costSeries a).pencil C)) :=
  (LetterCoefficients.costSeries a).isGreatest_nullity C

/-- The affine rank formula over the rational division ring of a free extension. -/
theorem letterNullity_freeExtension (C : Option ι → Matrix m n E) :
    IsGreatest {d : ℤ | ∃ U : Submodule Eᵐᵒᵖ (n → E),
      d = Module.finrank Eᵐᵒᵖ U - Module.finrank Eᵐᵒᵖ (divisionPencilImage C U)}
      (rightNullity (evalDivisionPencil FreeExtension.coeffIncl C FreeExtension.letter)) := by
  rw [← rightNullity_map_ringHom (FreeExtension.seriesIncl (ι := ι))]
  have heval : (evalDivisionPencil FreeExtension.coeffIncl C FreeExtension.letter).map
      (FreeExtension.seriesIncl (ι := ι)) =
        (LetterCoefficients.costSeries (0 : ι → ℤ)).pencil C := by
    apply Matrix.ext
    intro i j
    simp only [LetterCoefficients.pencil, evalDivisionPencil, Matrix.map_apply, map_add,
      map_sum, map_mul, FreeExtension.seriesIncl_coeffIncl, FreeExtension.seriesIncl_letter]
    rfl
  rw [heval]
  exact letterNullity_series 0 C

end

end SkewFields
