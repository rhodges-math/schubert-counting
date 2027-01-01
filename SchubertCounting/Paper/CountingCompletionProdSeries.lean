module

public import SchubertCounting.Paper.CountingCompletionBound
public import SchubertCounting.SkewFields.ProductCoeff

/-!
# Series on `F × ℤ` for multiplication by a series in the old space

`ℳ = 𝕜((F × ℤ))` (`SkewFields.ExtGroup`), with central coefficients `K₀ = 𝕜((z))`
(`CentralCoeffs.ext`).

* `Counting.constEmb a : 𝕜((F)) →+* ℳ`: a series on `F` as a series on `F × ℤ` with central
  exponent zero (the inclusion `w ↦ [w] z⁰` preserves the orders, since `ρ([w]) + 0 = ρ(w)`); its
  coefficients are those of the series at central exponent zero (`Counting.coeff_constEmb`).
* `Counting.prefixPart p A` (`A_p`): the terms of `A` at group elements whose reduced word begins
  with `p`; `Counting.derivSeries p A = [p]⁻¹ A_p`. For a reduced prefix `p` its coefficient
  function is the derivative of `A` at `p` (`Counting.wordCoeff_derivSeries`): the suffix left
  after removing `p` has no cancellation with `p` (`Counting.not_prefix_reduce`).
-/

@[expose] public section

namespace Counting

open SkewFields

section Words

variable {ι : Type*} [DecidableEq ι]

/-- If `p s` is not reduced (for reduced `p`, `s`), its reduction does not begin with `p`. -/
theorem not_prefix_reduce {p s : Word ι} (hs : FreeGroup.IsReduced s)
    (hps : ¬ FreeGroup.IsReduced (p ++ s)) : ¬ p <+: FreeGroup.reduce (p ++ s) := by
  rintro ⟨t, ht⟩
  have hred : FreeGroup.IsReduced (p ++ t) := by
    rw [ht, ← FreeGroup.toWord_mk]
    exact FreeGroup.isReduced_toWord
  have e1 : FreeGroup.mk (p ++ t) = FreeGroup.mk (p ++ s) := by
    rw [ht, FreeGroup.reduce.self]
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mul_right_inj] at e1
  have e2 : t = s := by
    have := congrArg FreeGroup.toWord e1
    rwa [FreeGroup.toWord_mk, FreeGroup.toWord_mk,
      (hred.infix (List.suffix_append p t).isInfix).reduce_eq, hs.reduce_eq] at this
  rw [e2] at ht
  exact hps (FreeGroup.IsReduced.of_reduce_eq ht.symm)

end Words

variable {ι : Type*} (a : ι → ℤ)

/-- The inclusion `F → F × ℤ`, `w ↦ [w] z⁰`, at costs `a`. -/
def constHom : CostGroup ι a →* ExtGroup ι a where
  toFun g := ExtGroup.mk a (CostGroup.toFreeGroup g) 0
  map_one' := ExtGroup.ext_iff'.2 ⟨by simp; rfl, rfl⟩
  map_mul' g h := ExtGroup.ext_iff'.2 ⟨by simp [ExtGroup.word_mul],
    by simp [ExtGroup.zexp_mul]⟩

/-- The value of the inclusion `F → F × ℤ`. -/
theorem constHom_apply (g : CostGroup ι a) :
    constHom a g = ExtGroup.mk a (CostGroup.toFreeGroup g) 0 := rfl

variable [LinearOrder ι] [WellFoundedLT ι] (k : Type*) [Field k]

/-- The inclusion `w ↦ [w] z⁰` preserves the orders. -/
theorem constHom_strictMono : StrictMono (constHom a) := fun g h hgh => by
  rw [CostGroup.lt_iff] at hgh
  rw [ExtGroup.lt_iff]
  simpa [constHom_apply, ExtGroup.val] using hgh

/-- A series on `F` as a series on `F × ℤ` with central exponent zero. -/
noncomputable def constEmb : SeriesField k ι a →+* MNSeries (ExtGroup ι a) k :=
  MNSeries.embDomainHom (constHom a) (constHom_strictMono a).injective
    (constHom_strictMono a).monotone

/-- The coefficients of `constEmb B`: those of `B` at central exponent zero. -/
theorem coeff_constEmb (B : SeriesField k ι a) (w : FreeGroup ι) (j : ℤ) :
    (constEmb a k B).coeff (ExtGroup.mk a w j) =
      if j = 0 then B.coeff (CostGroup.ofFreeGroup a w) else 0 := by
  rw [constEmb, MNSeries.embDomainHom_apply]
  split_ifs with hj
  · subst hj
    exact MNSeries.coeff_embDomain _ _ _ B (CostGroup.ofFreeGroup a w)
  · refine MNSeries.coeff_embDomain_of_notMem _ _ _ B ?_
    rintro ⟨x, hx⟩
    exact hj (by have := congrArg ExtGroup.zexp hx; simpa [constHom_apply] using this.symm)

variable {a k}

/-- **`A_p`**: the terms of `A` at the group elements whose reduced word begins with `p`. -/
def prefixPart (p : Word ι) (A : MNSeries (ExtGroup ι a) k) : MNSeries (ExtGroup ι a) k :=
  ⟨fun g => if p <+: (ExtGroup.word g).toWord then A.coeff g else 0,
    A.isPWO_support.mono fun g hg => by
      by_contra h
      exact hg (by simp only [Function.mem_support, not_not] at h; simp [h])⟩

/-- The coefficients of `A_p`. -/
theorem coeff_prefixPart (p : Word ι) (A : MNSeries (ExtGroup ι a) k) (g : ExtGroup ι a) :
    (prefixPart p A).coeff g = if p <+: (ExtGroup.word g).toWord then A.coeff g else 0 := rfl

/-- **The derivative as a group series**: `∂_p A = [p]⁻¹ A_p`. -/
noncomputable def derivSeries (p : Word ι) (A : MNSeries (ExtGroup ι a) k) :
    MNSeries (ExtGroup ι a) k :=
  MNSeries.of ((ExtGroup.proj a).σ (FreeGroup.mk p))⁻¹ * prefixPart p A

/-- The coefficients of `[p]⁻¹ A_p`. -/
theorem coeff_derivSeries (p : Word ι) (A : MNSeries (ExtGroup ι a) k) (w : FreeGroup ι)
    (j : ℤ) : (derivSeries p A).coeff (ExtGroup.mk a w j) =
      if p <+: (FreeGroup.mk p * w).toWord then A.coeff (ExtGroup.mk a (FreeGroup.mk p * w) j)
      else 0 := by
  rw [derivSeries, MNSeries.coeff_of_mul, inv_inv, coeff_prefixPart]
  have : (ExtGroup.proj a).σ (FreeGroup.mk p) * ExtGroup.mk a w j =
      ExtGroup.mk a (FreeGroup.mk p * w) j :=
    ExtGroup.ext_iff'.2 ⟨by simp [ExtGroup.word_mul, ExtGroup.proj_σ],
      by simp [ExtGroup.zexp_mul, ExtGroup.proj_σ]⟩
  rw [this, ExtGroup.word_mk]

/-- **The coefficient function of `[p]⁻¹ A_p` is the derivative of `A` at `p`**.
-/
theorem wordCoeff_derivSeries (p : Word ι) (A : MNSeries (ExtGroup ι a) k) :
    (CentralCoeffs.ext k a).wordCoeff (derivSeries p A) =
      wordDeriv ((CentralCoeffs.ext k a).wordCoeff A) p := by
  funext s
  rw [wordDeriv_apply]
  by_cases hs : FreeGroup.IsReduced s
  · rw [CentralCoeffs.wordCoeff_of_isReduced _ hs]
    by_cases hps : FreeGroup.IsReduced (p ++ s)
    · rw [CentralCoeffs.wordCoeff_of_isReduced _ hps]
      refine laur_ext fun j => ?_
      rw [coeffL, coeffL, CentralCoeffs.coeff_ext_coeffAt, CentralCoeffs.coeff_ext_coeffAt,
        coeff_derivSeries, FreeGroup.mul_mk, FreeGroup.toWord_mk, hps.reduce_eq,
        ite_eq_left (List.prefix_append p s)]
    · rw [CentralCoeffs.wordCoeff_of_not_isReduced _ hps]
      refine laur_ext fun j => ?_
      rw [coeffL, CentralCoeffs.coeff_ext_coeffAt, coeff_derivSeries, FreeGroup.mul_mk,
        FreeGroup.toWord_mk, ite_eq_right (not_prefix_reduce hs hps)]
      rfl
  · rw [CentralCoeffs.wordCoeff_of_not_isReduced _ hs,
      CentralCoeffs.wordCoeff_of_not_isReduced _
        fun h => hs (h.infix (List.suffix_append p s).isInfix)]

end Counting
