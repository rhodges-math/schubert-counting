module

public import SchubertCounting.Paper.CountingSkewFull
public import SchubertCounting.SkewFields.InversePieces

/-!
# The inverse of a series in full canonical form

Let `f ≠ 0` be given by its full canonical representation `(α, M, β)` with state words `p` for
the order `≺ = SkewFields.wordPrec a`, and let `c [w₀]` be its first term (`firstTerm β = some j`,
`w₀ = pⱼ`, `c = βⱼ`). The algorithm `SkewFields.LinRep.invCanon` computes, with
`g = c⁻¹ [w₀]⁻¹` and `r = 1 - g f`:

1. the full canonical form `(u, M', v)` of `r`;
2. the restart transitions `N_ℓ = M'_ℓ (I + v u)`;
3. the return sums `C_h` by `r₀²` simultaneous iterations of the stack recursion (the mirror
   form of the restarts, `SkewFields.LinRep.stackMat`);
4. the collected representation `(u C_*, N_ℓ C_ℓ, v)` with the reduction filter, plus the
   empty word, representing `(1 - r)⁻¹` (`SkewFields.LinRep.wordCoeff_geom`);
5. the product with `g` and its full canonical form.

* `support_one_sub_gSeries_mul`: the support of `r` lies strictly above the identity.
* `seriesInverse`: the result is the full canonical representation of `f⁻¹`.

The positive cycles come from the full canonical form (`SkewFields.IsFullCanon.positiveCycles`),
the positive pieces of the canonical form of `r` from `SkewFields.IsFullCanon.positivePieces`,
and the well-foundedness of `≺` on prefixes with nonzero
derivative from the finite representations of `f`, `r` and `f⁻¹`
(`SkewFields.wellFounded_wordCoeff`).
-/

@[expose] public section

namespace Counting

open SkewFields

variable {k ι : Type*} [Field k] [DecidableEq k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι]
  [DecidableEq ι]

omit [DecidableEq ι] in
/-- For the inverse of a series: if `c [w₀]` is the first term of `f` and `g = c⁻¹ [w₀]⁻¹`,
then `r = 1 - g f` is supported strictly above the identity. -/
theorem support_one_sub_gSeries_mul (a : ι → ℤ) (f : SeriesField k ι a) {w₀ : Word ι} {c : k}
    (hw₀ : f.coeff (wordElt a w₀) = c) (hc0 : c ≠ 0)
    (hmin : ∀ x, f.coeff x ≠ 0 → wordElt a w₀ ≤ x) (x : CostGroup ι a)
    (hx : (1 - LinRep.gSeries a w₀ c * f).coeff x ≠ 0) : 1 < x := by
  by_contra hle
  apply hx
  rw [MNSeries.coeff_sub, LinRep.coeff_gSeries_mul]
  rcases (not_lt.1 hle).lt_or_eq with hlt | rfl
  · have h0 : f.coeff (wordElt a w₀ * x) = 0 := by
      by_contra hne
      have := hmin _ hne
      exact absurd this (not_le.2 (mul_lt_of_lt_one_right' _ hlt))
    rw [MNSeries.coeff_one, h0, mul_zero, sub_zero]
    exact ite_eq_right_iff.2 fun h => absurd h hlt.ne
  · rw [mul_one, hw₀, MNSeries.coeff_one_one, inv_mul_cancel₀ hc0, sub_self]

/-- **The inverse of a series.** Given the full canonical representation of `f ≠ 0` with first term
`βⱼ [pⱼ]`, the algorithm `invCanon` returns the full canonical representation of `f⁻¹`. -/
theorem seriesInverse (a : ι → ℤ) {f : SeriesField k ι a} {n : ℕ} {p : Fin n → Word ι}
    {α : Fin n → k} {M : ι × Bool → Matrix (Fin n) (Fin n) k} {β : Fin n → k}
    (hf : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β)
    {j : Fin n} (hj : firstTerm β = some j) :
    let P := LinRep.invCanon (wordPrec a) (LinRep.ofData α M β) (p j) (β j)
    IsFullCanon ((CentralCoeffs.free k a).wordCoeff f⁻¹) (wordPrec a) P.words P.rep.start
      P.rep.trans P.rep.term := by
  have hF : (CentralCoeffs.free k a).wordCoeff f = (LinRep.ofData α M β).eval :=
    funext fun w => by rw [LinRep.eval_ofData, hf.eval]
  have hwf := wellFounded_wordCoeff a _ f hF
  have hfc := hf.positiveCycles a hwf
  obtain ⟨h₁, h₂, -⟩ := hf.firstTerm_spec hwf hj
  obtain ⟨hc, -, hmin, -, -⟩ := full_firstTerm a f hf hj
  have hw₀r : FreeGroup.IsReduced (p j) := by
    by_contra h
    exact h₂ (by rw [← h₁]; exact CentralCoeffs.wordCoeff_of_not_isReduced _ h)
  have hg : (CentralCoeffs.free k a).wordCoeff (LinRep.gSeries a (p j) (β j)) =
      (LinRep.gRep (p j) (β j)).eval :=
    wordCoeff_monomial (isReduced_invRev hw₀r) (β j)⁻¹
  have hgf : (CentralCoeffs.free k a).wordCoeff (LinRep.gSeries a (p j) (β j) * f) =
      (LinRep.prodRep (LinRep.gRep (p j) (β j)) (LinRep.ofData α M β)).eval :=
    LinRep.wordCoeff_mul _ _ hg hF
      (show (LinRep.gRep (p j) (β j)).PositiveCycles a from LinRep.positiveCycles_pathRep _ _) hfc
  have hr := wordCoeff_one_sub _ hgf
  have hwr := wellFounded_wordCoeff a ((LinRep.rRep (LinRep.ofData α M β) (p j) (β j)).reindex
    (Fintype.equivFin _)) _ (funext fun w => by rw [LinRep.eval_reindex, hr]; rfl)
  have hcr := LinRep.canon_of_rep (wordPrec a) (hR_wordPrec a) hr hwr
  have hI1 : (LinRep.rCanon (wordPrec a) (LinRep.ofData α M β) (p j) (β j)).rep.PositiveCycles a :=
    hcr.positiveCycles a hwr
  have hpos : ∀ w, (CentralCoeffs.free k a).wordCoeff (1 - LinRep.gSeries a (p j) (β j) * f) w ≠ 0 →
      1 < wordProd (freeLetter a) w := fun w hw => by
    rw [wordCoeff_free] at hw
    split_ifs at hw with hred
    · rw [← wordElt_eq_wordProd]
      exact support_one_sub_gSeries_mul a f hc h₂ hmin _ hw
    · exact absurd rfl hw
  have hI4 : (LinRep.rCanon (wordPrec a) (LinRep.ofData α M β) (p j) (β j)).rep.PositivePieces a :=
    hcr.positivePieces a hwr hpos
  have hfi := LinRep.wordCoeff_inv_eq_invRep (wordPrec a) hw₀r h₁ h₂ hcr hI1 hI4
  have hwi := wellFounded_wordCoeff a ((LinRep.invRep _ (p j) (β j)).reindex
    (Fintype.equivFin _)) f⁻¹ (funext fun w => by rw [LinRep.eval_reindex, hfi])
  exact LinRep.isFullCanon_invCanon (wordPrec a) (hR_wordPrec a) hf hfc h₁ h₂ hwr hI1 hI4 hwi

end Counting
