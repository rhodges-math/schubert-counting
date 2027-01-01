module

public import SchubertCounting.SkewFields.ProductWords

/-! # The coefficients of a product

Let `f₁, f₂ ∈ k((F))` have coefficient functions represented by `(α, M, β)` and `(c, N, d)`,
both with positive cycles. At a reduced word `w` the coefficient of `f₁ f₂` is the sum over the
factorizations `[x][y] = [w]` with `x, y` reduced. These are uniquely of the form `x = u h`,
`y = h⁻¹ v` with `u v = w` (`SkewFields.exists_cancel`, `SkewFields.eq_of_cancel`), so
(`SkewFields.coeff_mul_eq_splitSum`)
`(f₁ f₂)(w) = ∑_{w = u v} ∑_h f₁(u h) f₂(h⁻¹ v) = ∑_{w = u v} α M_u C N_v d`
with the cancellation matrix `C`. Hence the filtered cut
representation `SkewFields.LinRep.prodRep` represents the product
(`SkewFields.LinRep.wordCoeff_mul`); it has dimension `(r₁ + r₂)(1 + |𝒜|)` and positive cycles.
-/

@[expose] public section

noncomputable section

namespace SkewFields

open Set Function Matrix FreeGroup

variable {k ι : Type*} [Field k] [LinearOrder ι] [Fintype ι] [DecidableEq ι] {a : ι → ℤ}

variable (a) in
/-- The group element `[X]` of a word, in the ordered free group at costs `a`. -/
def wordElt (X : Word ι) : CostGroup ι a := (costProj a).σ (FreeGroup.mk X)

omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] in
/-- The group element of a concatenation is the product of the group elements. -/
theorem wordElt_append (X Y : Word ι) : wordElt a (X ++ Y) = wordElt a X * wordElt a Y := by
  rw [wordElt, wordElt, wordElt, ← _root_.map_mul, mul_mk]

omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] in
/-- The group element of the inverse word is the inverse element. -/
theorem wordElt_invRev (X : Word ι) : wordElt a (invRev X) = (wordElt a X)⁻¹ := by
  rw [wordElt, wordElt, ← _root_.map_inv, inv_mk]

omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] in
/-- Words with the same group element give the same element of the free group. -/
theorem mk_eq_of_wordElt_eq {X Y : Word ι} (h : wordElt a X = wordElt a Y) : mk X = mk Y := by
  have := congrArg (costProj a).π h
  rwa [wordElt, wordElt, (costProj a).π_σ, (costProj a).π_σ] at this

open Classical in
/-- The coefficient function of a series: the coefficient at the group element of a reduced word,
and zero at unreduced words. -/
theorem wordCoeff_free (f : SeriesField k ι a) (X : Word ι) :
    (CentralCoeffs.free k a).wordCoeff f X =
      if FreeGroup.IsReduced X then f.coeff (wordElt a X) else 0 := by
  by_cases hX : FreeGroup.IsReduced X
  · rw [CentralCoeffs.wordCoeff_of_isReduced _ hX, CentralCoeffs.free_coeffAt, ite_eq_left hX]
    rfl
  · rw [CentralCoeffs.wordCoeff_of_not_isReduced _ hX, ite_eq_right hX]

variable (f₁ f₂ : SeriesField k ι a)

/-- The terms `f₁(u h) f₂(h⁻¹ v)` for `u v = w`, indexed by `((u, v), h)`. -/
def cutTerm (w : Word ι) (t : (Word ι × Word ι) × Word ι) : k :=
  if t.1.1 ++ t.1.2 = w then (CentralCoeffs.free k a).wordCoeff f₁ (t.1.1 ++ t.2) *
    (CentralCoeffs.free k a).wordCoeff f₂ (invRev t.2 ++ t.1.2) else 0

/-- The coefficient of a product at a reduced word `w` is the finite sum of the terms
`f₁(u h) f₂(h⁻¹ v)` over `u v = w`. -/
theorem coeff_mul_eq_finsum {w : Word ι} (hw : FreeGroup.IsReduced w) :
    (f₁ * f₂).coeff (wordElt a w) = ∑ᶠ t, cutTerm f₁ f₂ w t ∧
      (support (cutTerm f₁ f₂ w)).Finite := by
  classical
  set T : CostGroup ι a → k := fun x => f₁.coeff x * f₂.coeff (x⁻¹ * wordElt a w) with hT
  set S : Set ((Word ι × Word ι) × Word ι) := {t | t.1.1 ++ t.1.2 = w ∧
    FreeGroup.IsReduced (t.1.1 ++ t.2) ∧ FreeGroup.IsReduced (invRev t.2 ++ t.1.2)} with hS
  set φ : (Word ι × Word ι) × Word ι → CostGroup ι a := fun t => wordElt a (t.1.1 ++ t.2)
  have hinv : ∀ t ∈ S, (φ t)⁻¹ * wordElt a w = wordElt a (invRev t.2 ++ t.1.2) := by
    rintro ⟨⟨u, v⟩, h⟩ ⟨huv, -, -⟩
    simp only [φ, ← huv, wordElt_append, wordElt_invRev]
    group
  have hφS : ∀ t ∈ S, T (φ t) = cutTerm f₁ f₂ w t := by
    intro t ht
    rw [hT]
    dsimp only
    rw [hinv t ht, cutTerm, ite_eq_left ht.1, wordCoeff_free, wordCoeff_free, ite_eq_left ht.2.1,
      ite_eq_left ht.2.2]
  have hinj : InjOn φ S := by
    intro t ht t' ht' e
    have e₁ := eq_of_mk_eq_mk ht.2.1 ht'.2.1 (mk_eq_of_wordElt_eq e)
    have e₂ : wordElt a (invRev t.2 ++ t.1.2) = wordElt a (invRev t'.2 ++ t'.1.2) := by
      rw [← hinv t ht, ← hinv t' ht', e]
    have e₂' := eq_of_mk_eq_mk ht.2.2 ht'.2.2 (mk_eq_of_wordElt_eq e₂)
    obtain ⟨h₁, h₂, h₃⟩ := eq_of_cancel ht.1 ht'.1 e₁ e₂'
    exact Prod.ext (Prod.ext h₁ h₂) h₃
  have hsuppT : support T ⊆ φ '' S := by
    intro x hx
    set X := ((costProj a).π x).toWord
    set Y := ((costProj a).π (x⁻¹ * wordElt a w)).toWord
    obtain ⟨u, h, v, hX, hY, huv⟩ := exists_cancel Y X isReduced_toWord isReduced_toWord
    have hm : mk (u ++ v) = mk w := by
      have : mk X * mk Y = mk w := by
        simp only [X, Y, mk_toWord]
        rw [_root_.map_mul, _root_.map_inv, wordElt, (costProj a).π_σ, mul_inv_cancel_left]
      rw [← this, hX, hY, ← mul_mk, ← mul_mk, ← mul_mk, ← inv_mk]
      group
    have huvw := eq_of_mk_eq_mk huv hw hm
    refine ⟨((u, v), h), ⟨huvw, hX ▸ isReduced_toWord, hY ▸ isReduced_toWord⟩, ?_⟩
    change wordElt a (u ++ h) = x
    rw [← hX, wordElt, mk_toWord]
    rfl
  have hsuppG : support (cutTerm f₁ f₂ w) ⊆ S := by
    intro t ht
    simp only [cutTerm, mem_support] at ht
    by_cases h₀ : t.1.1 ++ t.1.2 = w
    · rw [ite_eq_left h₀] at ht
      refine ⟨h₀, ?_, ?_⟩
      · by_contra hr
        exact ht (by rw [CentralCoeffs.wordCoeff_of_not_isReduced _ hr, zero_mul])
      · by_contra hr
        exact ht (by rw [CentralCoeffs.wordCoeff_of_not_isReduced _ hr, mul_zero])
    · exact absurd (ite_eq_right h₀) ht
  refine ⟨?_, ?_⟩
  · rw [MNSeries.coeff_mul]
    change ∑ᶠ x, T x = _
    calc ∑ᶠ x, T x = ∑ᶠ x ∈ φ '' S, T x := by
          rw [finsum_mem_def, indicator_eq_self.mpr hsuppT]
      _ = ∑ᶠ t ∈ S, T (φ t) := finsum_mem_image hinj
      _ = ∑ᶠ t ∈ S, cutTerm f₁ f₂ w t := finsum_mem_congr rfl hφS
      _ = ∑ᶠ t, cutTerm f₁ f₂ w t := by rw [finsum_mem_def, indicator_eq_self.mpr hsuppG]
  · refine Finite.of_finite_image ((MNSeries.finite_mulTerms f₁ f₂ (wordElt a w)).subset ?_)
      (hinj.mono hsuppG)
    rintro _ ⟨t, ht, rfl⟩
    change T (φ t) ≠ 0
    rw [hφS t (hsuppG ht)]
    exact ht

/-- The coefficient of a product at a reduced word `w`:
`(f₁ f₂)(w) = ∑_{w = u v} ∑_h f₁(u h) f₂(h⁻¹ v)`. -/
theorem coeff_mul_eq_splitSum {w : Word ι} (hw : FreeGroup.IsReduced w) :
    (f₁ * f₂).coeff (wordElt a w) = splitSum w (fun u v =>
      ∑ᶠ h, (CentralCoeffs.free k a).wordCoeff f₁ (u ++ h) *
        (CentralCoeffs.free k a).wordCoeff f₂ (invRev h ++ v)) := by
  obtain ⟨e, hfin⟩ := coeff_mul_eq_finsum f₁ f₂ hw
  rw [e, finsum_curry _ hfin, splitSum_eq_finsum]
  refine finsum_congr fun p => ?_
  by_cases hp : p.1 ++ p.2 = w
  · rw [ite_eq_left hp]
    exact finsum_congr fun h => by rw [cutTerm, ite_eq_left hp]
  · rw [ite_eq_right hp]
    exact finsum_eq_zero_of_forall_eq_zero fun h => by rw [cutTerm, ite_eq_right hp]

end SkewFields
