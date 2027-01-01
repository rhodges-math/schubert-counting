module

public import SchubertCounting.SkewFields.InverseReps

/-! # Coefficient functions of `1`, monomials and full canonical data

* `SkewFields.wordCoeff_one`, `SkewFields.wordCoeff_monomial`: the coefficient functions of `1`
  and of `d [y]` (`y` reduced) are represented by `oneRep` and `pathRep y d`.
* `SkewFields.wordCoeff_one_sub`: the coefficient function of `1 - x`.
* `SkewFields.IsFullCanon.trans_mul_trans_inv`: a full canonical representation of a series has
  `M_ℓ M_{ℓ⁻¹} = 0`, since the coefficient function vanishes on unreduced words.
-/

@[expose] public section

noncomputable section

namespace SkewFields

open Matrix FreeGroup

variable {k ι : Type*} [Field k] [LinearOrder ι] [Fintype ι] [DecidableEq ι] {a : ι → ℤ}

omit [LinearOrder ι] [Fintype ι] in
/-- A reduced word represents the identity only when it is empty. -/
theorem wordElt_eq_one {w : Word ι} (hw : FreeGroup.IsReduced w) :
    wordElt a w = 1 ↔ w = [] := by
  constructor
  · intro h
    have := mk_eq_of_wordElt_eq (h.trans (show (1 : CostGroup ι a) = wordElt a [] from
      by rw [wordElt, show FreeGroup.mk ([] : Word ι) = 1 from rfl, _root_.map_one]))
    exact eq_of_mk_eq_mk hw (by simp [FreeGroup.IsReduced]) this
  · rintro rfl
    rw [wordElt, show FreeGroup.mk ([] : Word ι) = 1 from rfl, _root_.map_one]

/-- The coefficient function of `1`. -/
theorem wordCoeff_one :
    (CentralCoeffs.free k a).wordCoeff 1 = (LinRep.oneRep : LinRep k (ι × Bool) Unit).eval := by
  classical
  funext w
  rw [wordCoeff_free, LinRep.eval_oneRep]
  by_cases hw : FreeGroup.IsReduced w
  · rw [ite_eq_left hw, MNSeries.coeff_one]
    by_cases h0 : w = []
    · rw [ite_eq_left ((wordElt_eq_one hw).mpr h0), ite_eq_left h0]
    · rw [ite_eq_right (mt (wordElt_eq_one hw).mp h0), ite_eq_right h0]
  · rw [ite_eq_right hw, ite_eq_right (by rintro rfl; exact hw (by simp [FreeGroup.IsReduced]))]

/-- The coefficient function of the monomial `d [y]`, `y` reduced. -/
theorem wordCoeff_monomial {y : Word ι} (hy : FreeGroup.IsReduced y) (d : k) :
    (CentralCoeffs.free k a).wordCoeff (MNSeries.C d * MNSeries.of (wordElt a y)) =
      (LinRep.pathRep y d).eval := by
  classical
  funext w
  rw [wordCoeff_free, LinRep.eval_pathRep, MNSeries.C_apply, MNSeries.coeff_single_mul, inv_one,
    one_mul, MNSeries.of_apply, MNSeries.coeff_single]
  by_cases hw : FreeGroup.IsReduced w
  · rw [ite_eq_left hw]
    by_cases e : w = y
    · subst e; simp
    · rw [ite_eq_right e, ite_eq_right fun h => e (eq_of_mk_eq_mk hw hy (mk_eq_of_wordElt_eq h)),
        mul_zero]
  · rw [ite_eq_right hw, ite_eq_right (by rintro rfl; exact hw hy)]

/-- The coefficient function of `-x` is the negative of the coefficient function of `x`. -/
theorem wordCoeff_neg (x : SeriesField k ι a) :
    (CentralCoeffs.free k a).wordCoeff (-x) = -(CentralCoeffs.free k a).wordCoeff x := by
  funext w
  have := (CentralCoeffs.free k a).wordCoeff_add x (-x) w
  rw [add_neg_cancel, CentralCoeffs.wordCoeff_zero] at this
  exact eq_neg_of_add_eq_zero_right this.symm

/-- The coefficient function of `1 - x`. -/
theorem wordCoeff_one_sub {σ : Type*} [Fintype σ] [DecidableEq σ] (x : SeriesField k ι a)
    {R : LinRep k (ι × Bool) σ} (hx : (CentralCoeffs.free k a).wordCoeff x = R.eval) :
    (CentralCoeffs.free k a).wordCoeff (1 - x) =
      (LinRep.addRep LinRep.oneRep (LinRep.scaleRep (-1) R)).eval := by
  funext w
  rw [sub_eq_add_neg, CentralCoeffs.wordCoeff_add, wordCoeff_neg, wordCoeff_one,
    hx, LinRep.eval_addRep, LinRep.eval_scaleRep, Pi.neg_apply, neg_one_mul]

end SkewFields
