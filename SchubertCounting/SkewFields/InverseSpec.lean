module

public import SchubertCounting.SkewFields.InverseAssembly

/-! # Correctness of the inverse algorithm

`SkewFields.LinRep.isFullCanon_invCanon`: the algorithm `invCanon` returns the full canonical
representation of `f⁻¹`. `SkewFields.LinRep.wordCoeff_inv_eq_invRep`: the coefficient function
of `f⁻¹` is represented by `invRep` (before the canonical form).
-/

@[expose] public section

noncomputable section

namespace SkewFields

open Matrix FreeGroup

namespace LinRep

variable {k ι : Type*} [Field k] [DecidableEq k] [LinearOrder ι] [Fintype ι] [DecidableEq ι]
  {a : ι → ℤ} (rel : Word ι → Word ι → Prop) [DecidableRel rel]

omit [DecidableEq k] in
/-- The monomial `g = c⁻¹ [w₀]⁻¹` makes the constant term of `g f` equal to one. -/
theorem coeff_gSeries_mul_one {w₀ : Word ι} (hw₀ : FreeGroup.IsReduced w₀) {c : k}
    (f : SeriesField k ι a) (hc : (CentralCoeffs.free k a).wordCoeff f w₀ = c) (hc0 : c ≠ 0) :
    (gSeries a w₀ c * f).coeff 1 = 1 := by
  rw [gSeries, mul_assoc, MNSeries.C_apply, MNSeries.coeff_single_mul, inv_one, one_mul,
    MNSeries.coeff_of_mul, wordElt_invRev, inv_inv, mul_one, ← hc,
    wordCoeff_free, ite_eq_left hw₀, inv_mul_cancel₀ (by rwa [← hc, wordCoeff_free,
      ite_eq_left hw₀] at hc0)]

omit [DecidableEq k] [DecidableRel rel] in
/-- The coefficient function of `f⁻¹ = (1 + r (1 - r)⁻¹) g` is represented by `invRep`, from the
full canonical form `Rr` of `r = 1 - g f`. -/
theorem wordCoeff_inv_eq_invRep [IsStrictTotalOrder (Word ι) rel] {f : SeriesField k ι a}
    {w₀ : Word ι} {c : k} (hw₀r : FreeGroup.IsReduced w₀)
    (hw₀ : (CentralCoeffs.free k a).wordCoeff f w₀ = c) (hc0 : c ≠ 0) {m : ℕ}
    {Rr : LinRep k (ι × Bool) (Fin m)} {words : Fin m → Word ι}
    (hcr : IsFullCanon ((CentralCoeffs.free k a).wordCoeff (1 - gSeries a w₀ c * f)) rel words
      Rr.start Rr.trans Rr.term)
    (hI1 : Rr.PositiveCycles a) (hI4 : Rr.PositivePieces a) :
    (CentralCoeffs.free k a).wordCoeff f⁻¹ = (invRep Rr w₀ c).eval := by
  have hg : (CentralCoeffs.free k a).wordCoeff (gSeries a w₀ c) = (gRep w₀ c).eval :=
    wordCoeff_monomial (isReduced_invRev hw₀r) c⁻¹
  set r := 1 - gSeries a w₀ c * f with hrdef
  have hRr : (CentralCoeffs.free k a).wordCoeff r = Rr.eval :=
    funext fun w => by rw [hcr.eval, ← eval_ofData]; rfl
  have hMM : ∀ ℓ, Rr.trans ℓ * Rr.trans (letterInv ℓ) = 0 := hcr.trans_mul_trans_inv
  have hgf1 := coeff_gSeries_mul_one hw₀r f hw₀ hc0
  have hr1 : r.coeff 1 = 0 := by
    rw [hrdef, MNSeries.coeff_sub, hgf1, MNSeries.coeff_one_one, sub_self]
  have huv : Rr.start ⬝ᵥ Rr.term = 0 := by
    have := congrFun hRr []
    rw [eval, mat_nil, one_mulVec, wordCoeff_free, ite_eq_left (by simp [FreeGroup.IsReduced]),
      show wordElt a ([] : Word ι) = 1 from (wordElt_eq_one (by simp [FreeGroup.IsReduced])).mpr
        rfl, hr1] at this
    exact this.symm
  have hgeom := wordCoeff_geom Rr hI1 hI4 hMM huv hRr
  have h1r : (1 : SeriesField k ι a) - r ≠ 0 := by
    intro h
    have := congrArg (fun x : SeriesField k ι a => x.coeff 1) h
    simp only [MNSeries.coeff_sub, MNSeries.coeff_one_one, hr1, sub_zero,
      MNSeries.coeff_zero] at this
    exact one_ne_zero this
  have hq : (CentralCoeffs.free k a).wordCoeff (1 - r)⁻¹ =
      ((addRep (oneRep (L := ι × Bool)) (filter Rr.geomRep)).reindex
        (Fintype.equivFin _)).eval := by
    have e : (1 - r)⁻¹ = 1 + r * (1 - r)⁻¹ := by
      calc (1 - r)⁻¹ = ((1 - r) + r) * (1 - r)⁻¹ := by rw [sub_add_cancel, one_mul]
        _ = 1 + r * (1 - r)⁻¹ := by rw [add_mul, mul_inv_cancel₀ h1r]
    funext w
    rw [e, CentralCoeffs.wordCoeff_add, wordCoeff_one, eval_reindex, eval_addRep]
    exact congrArg _ (congrFun hgeom w)
  have hgf0 : gSeries a w₀ c * f ≠ 0 := by
    intro h; rw [h, MNSeries.coeff_zero] at hgf1; exact zero_ne_one hgf1
  have hinv : f⁻¹ = (1 - r)⁻¹ * gSeries a w₀ c := by
    rw [hrdef, sub_sub_cancel, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (left_ne_zero_of_mul hgf0),
      mul_one]
  rw [hinv]
  exact wordCoeff_mul _ _ hq hg
    (positiveCycles_reindex _ (positiveCycles_addRep positiveCycles_oneRep
      (positiveCycles_filter _ (Rr.positiveCycles_geomRep hI1 hI4))))
    (show (gRep w₀ c).PositiveCycles a from positiveCycles_pathRep _ _)

/-- Correctness of the second half: from the full canonical form `Rr` of `r = 1 - g f`. -/
theorem isFullCanon_invCanonOf (hR : ∀ u v w, rel u v → rel (u ++ w) (v ++ w))
    [IsStrictTotalOrder (Word ι) rel] {f : SeriesField k ι a} {w₀ : Word ι} {c : k}
    (hw₀r : FreeGroup.IsReduced w₀) (hw₀ : (CentralCoeffs.free k a).wordCoeff f w₀ = c)
    (hc0 : c ≠ 0) {m : ℕ} {Rr : LinRep k (ι × Bool) (Fin m)} {words : Fin m → Word ι}
    (hcr : IsFullCanon ((CentralCoeffs.free k a).wordCoeff (1 - gSeries a w₀ c * f)) rel words
      Rr.start Rr.trans Rr.term)
    (hI1 : Rr.PositiveCycles a) (hI4 : Rr.PositivePieces a)
    (hwi : WellFounded fun p q =>
      (fun s => (CentralCoeffs.free k a).wordCoeff f⁻¹ (p ++ s)) ≠ 0 ∧ rel p q) :
    IsFullCanon ((CentralCoeffs.free k a).wordCoeff f⁻¹) rel (invCanonOf rel Rr w₀ c).words
      (invCanonOf rel Rr w₀ c).rep.start (invCanonOf rel Rr w₀ c).rep.trans
      (invCanonOf rel Rr w₀ c).rep.term :=
  canon_of_rep rel hR (wordCoeff_inv_eq_invRep rel hw₀r hw₀ hc0 hcr hI1 hI4) hwi

/-- **Correctness of the inverse algorithm**: `invCanon` returns the full canonical representation
of `f⁻¹`. -/
theorem isFullCanon_invCanon (hR : ∀ u v w, rel u v → rel (u ++ w) (v ++ w))
    [IsStrictTotalOrder (Word ι) rel] {f : SeriesField k ι a} {n : ℕ} {p : Fin n → Word ι}
    {α : Fin n → k} {M : ι × Bool → Matrix (Fin n) (Fin n) k} {β : Fin n → k}
    (hf : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) rel p α M β)
    (hfc : (ofData α M β).PositiveCycles a) {w₀ : Word ι} {c : k}
    (hw₀ : (CentralCoeffs.free k a).wordCoeff f w₀ = c) (hc0 : c ≠ 0)
    (hwr : WellFounded fun p q =>
      (fun s => (CentralCoeffs.free k a).wordCoeff (1 - gSeries a w₀ c * f) (p ++ s)) ≠ 0 ∧
        rel p q)
    (hI1 : (rCanon rel (ofData α M β) w₀ c).rep.PositiveCycles a)
    (hI4 : (rCanon rel (ofData α M β) w₀ c).rep.PositivePieces a)
    (hwi : WellFounded fun p q =>
      (fun s => (CentralCoeffs.free k a).wordCoeff f⁻¹ (p ++ s)) ≠ 0 ∧ rel p q) :
    IsFullCanon ((CentralCoeffs.free k a).wordCoeff f⁻¹) rel
      (invCanon rel (ofData α M β) w₀ c).words (invCanon rel (ofData α M β) w₀ c).rep.start
      (invCanon rel (ofData α M β) w₀ c).rep.trans (invCanon rel (ofData α M β) w₀ c).rep.term := by
  have hF : (CentralCoeffs.free k a).wordCoeff f = (ofData α M β).eval :=
    funext fun w => by rw [eval_ofData, hf.eval]
  have hw₀r : FreeGroup.IsReduced w₀ := by
    by_contra h
    exact hc0 (by rw [← hw₀]; exact CentralCoeffs.wordCoeff_of_not_isReduced _ h)
  have hg : (CentralCoeffs.free k a).wordCoeff (gSeries a w₀ c) = (gRep w₀ c).eval :=
    wordCoeff_monomial (isReduced_invRev hw₀r) c⁻¹
  have hgf : (CentralCoeffs.free k a).wordCoeff (gSeries a w₀ c * f) =
      (prodRep (gRep w₀ c) (ofData α M β)).eval :=
    wordCoeff_mul _ _ hg hF (show (gRep w₀ c).PositiveCycles a from positiveCycles_pathRep _ _)
      hfc
  have hr := wordCoeff_one_sub _ hgf
  have hcr := canon_of_rep rel hR hr hwr
  exact isFullCanon_invCanonOf rel hR hw₀r hw₀ hc0 hcr hI1 hI4 hwi

end LinRep

end SkewFields
