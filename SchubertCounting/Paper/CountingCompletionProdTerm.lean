module

public import SchubertCounting.Paper.CountingCompletionProdSeries
public import SchubertCounting.Paper.CountingCompletionProdCoord

/-!
# The terms of a product with a series on `F`

`ℳ = 𝕜((F × ℤ))`, `B ∈ 𝕜((F))` embedded with central exponent zero (`Counting.constEmb`).

* `Counting.coeff_mul_constEmb`: the coefficient of `X B` at `[w] z^j` is
  `∑ₓ X(x) B([word x]⁻¹ [w])` over the `x` with central exponent `j`.
* `Counting.cutRed p` (`R_p`): keep the suffixes `s` with `p s` reduced. For reduced `p` it
  depends only on the last letter of `p`, or the empty start (`Counting.cutRed_eq_last`).
* `Counting.wordDeriv_mul_split`: `∂_p(AB) = R_p((∂_p A) B) + R_p(∂_p((A - A_p) B))`.
* `Counting.cancel_suffix`: if `p` is not a prefix of the reduced word of `u`, the reduced word
  `v` of `u⁻¹ [p]` satisfies `u⁻¹[p s] = [v s]` with `v s` reduced whenever `p s` is reduced.
-/

@[expose] public section

namespace Counting

open SkewFields

section Cut

variable {ι M : Type*} (R : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

open Classical in
/-- **`R_p`**: the restriction to the suffixes `s` for which `p s` is reduced. -/
noncomputable def cutRed (p : Word ι) : (Word ι → M) →ₗ[R] (Word ι → M) where
  toFun g s := if FreeGroup.IsReduced (p ++ s) then g s else 0
  map_add' g h := funext fun s => by simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c g := funext fun s => by
    simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

open Classical in
/-- The value of `R_p g` at `s`. -/
theorem cutRed_apply (p : Word ι) (g : Word ι → M) (s : Word ι) :
    cutRed R p g s = if FreeGroup.IsReduced (p ++ s) then g s else 0 := rfl

/-- For reduced `p`, `R_p` depends only on the last letter of `p`, or the empty start. -/
theorem cutRed_eq_last {p : Word ι} (hp : FreeGroup.IsReduced p) :
    cutRed (M := M) R p = cutRed R p.getLast?.toList := by
  refine LinearMap.ext fun g => funext fun s => ?_
  rw [cutRed_apply, cutRed_apply]
  rcases List.eq_nil_or_concat p with h | ⟨q, ℓ, rfl⟩
  · rw [h]; rfl
  · rw [List.concat_eq_append] at hp ⊢
    rw [List.getLast?_concat, Option.toList_some]
    congr 1
    refine propext ⟨fun h => h.infix ⟨q, [], by simp⟩, fun h => ?_⟩
    simpa using hp.append_overlap h (List.cons_ne_nil ℓ [])

end Cut

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] {a : ι → ℤ} {k : Type*} [Field k]

omit [LinearOrder ι] [WellFoundedLT ι] in
/-- `x⁻¹ [w] z^j = [word x⁻¹ w] z^{j - zexp x}`. -/
theorem inv_mul_mk (x : ExtGroup ι a) (w : FreeGroup ι) (j : ℤ) :
    x⁻¹ * ExtGroup.mk a w j = ExtGroup.mk a ((ExtGroup.word x)⁻¹ * w) (j - ExtGroup.zexp x) := by
  refine ExtGroup.ext_iff'.2 ⟨rfl, ?_⟩
  rw [ExtGroup.zexp_mul, ExtGroup.zexp_mk, ExtGroup.zexp_mk]
  change -ExtGroup.zexp x + j = _
  ring

/-- The term of the product coefficient of `X B` at `x`. -/
theorem mul_constEmb_term (X : MNSeries (ExtGroup ι a) k) (B : SeriesField k ι a)
    (w : FreeGroup ι) (j : ℤ) (x : ExtGroup ι a) :
    X.coeff x * (constEmb a k B).coeff (x⁻¹ * ExtGroup.mk a w j) = X.coeff x *
      if ExtGroup.zexp x = j then B.coeff (CostGroup.ofFreeGroup a ((ExtGroup.word x)⁻¹ * w))
      else 0 := by
  rw [inv_mul_mk, coeff_constEmb]
  congr 1
  exact if_congr (sub_eq_zero.trans eq_comm) rfl rfl

/-- **The coefficient of `X B` at `[w] z^j`.** -/
theorem coeff_mul_constEmb (X : MNSeries (ExtGroup ι a) k) (B : SeriesField k ι a)
    (w : FreeGroup ι) (j : ℤ) : (X * constEmb a k B).coeff (ExtGroup.mk a w j) =
      ∑ᶠ x, X.coeff x * if ExtGroup.zexp x = j then
        B.coeff (CostGroup.ofFreeGroup a ((ExtGroup.word x)⁻¹ * w)) else 0 := by
  rw [MNSeries.coeff_mul]
  exact finsum_congr fun x => mul_constEmb_term X B w j x

/-- Multiplying by `[p]⁻¹` shifts the coefficient function by `p` on reduced `p s`. -/
theorem wordCoeff_ofInv_mul {p s : Word ι} (hps : FreeGroup.IsReduced (p ++ s))
    (Y : MNSeries (ExtGroup ι a) k) :
    (CentralCoeffs.ext k a).wordCoeff
        (MNSeries.of ((ExtGroup.proj a).σ (FreeGroup.mk p))⁻¹ * Y) s =
      (CentralCoeffs.ext k a).wordCoeff Y (p ++ s) := by
  have hs : FreeGroup.IsReduced s := hps.infix (List.suffix_append p s).isInfix
  rw [CentralCoeffs.wordCoeff_of_isReduced _ hs, CentralCoeffs.wordCoeff_of_isReduced _ hps]
  refine laur_ext fun j => ?_
  rw [coeffL, coeffL, CentralCoeffs.coeff_ext_coeffAt, CentralCoeffs.coeff_ext_coeffAt,
    MNSeries.coeff_of_mul, inv_inv]
  congr 1
  exact ExtGroup.ext_iff'.2 ⟨by simp [ExtGroup.word_mul, ExtGroup.proj_σ, FreeGroup.mul_mk],
    by simp [ExtGroup.zexp_mul, ExtGroup.proj_σ]⟩

/-- **The splitting of a derivative of `AB`** at a reduced prefix `p`. -/
theorem wordDeriv_mul_split (p : Word ι) (A : MNSeries (ExtGroup ι a) k)
    (B : SeriesField k ι a) :
    wordDeriv ((CentralCoeffs.ext k a).wordCoeff (A * constEmb a k B)) p =
      cutRed (Laurent k) p
          ((CentralCoeffs.ext k a).wordCoeff (derivSeries p A * constEmb a k B)) +
      cutRed (Laurent k) p (wordDeriv ((CentralCoeffs.ext k a).wordCoeff
        ((A - prefixPart p A) * constEmb a k B)) p) := by
  funext s
  rw [Pi.add_apply, cutRed_apply, cutRed_apply, wordDeriv_apply, wordDeriv_apply]
  split_ifs with hps
  · rw [derivSeries, mul_assoc, wordCoeff_ofInv_mul hps, ← CentralCoeffs.wordCoeff_add,
      ← add_mul, add_sub_cancel]
  · rw [CentralCoeffs.wordCoeff_of_not_isReduced _ hps, add_zero]

omit [WellFoundedLT ι] in
/-- **Cancellation against a non-prefix**. -/
theorem cancel_suffix {p : Word ι} (hp : FreeGroup.IsReduced p) {u : FreeGroup ι}
    (hu : ¬ p <+: u.toWord) {s : Word ι} (hps : FreeGroup.IsReduced (p ++ s)) :
    u⁻¹ * FreeGroup.mk (p ++ s) = FreeGroup.mk ((u⁻¹ * FreeGroup.mk p).toWord ++ s) ∧
      FreeGroup.IsReduced ((u⁻¹ * FreeGroup.mk p).toWord ++ s) := by
  have hX : FreeGroup.IsReduced (FreeGroup.invRev u.toWord) :=
    isReduced_invRev FreeGroup.isReduced_toWord
  obtain ⟨u0, h, v0, hXe, hYe, hr⟩ := exists_cancel p _ hX hp
  have hinv : u⁻¹ = FreeGroup.mk (u0 ++ h) := by
    rw [← hXe, ← FreeGroup.inv_mk, FreeGroup.mk_toWord]
  have hm : u⁻¹ * FreeGroup.mk p = FreeGroup.mk (u0 ++ v0) := by
    rw [hinv, hYe]
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  have hv : (u⁻¹ * FreeGroup.mk p).toWord = u0 ++ v0 := by
    rw [hm, FreeGroup.toWord_mk, hr.reduce_eq]
  have hv0 : v0 ≠ [] := by
    rintro rfl
    refine hu ⟨FreeGroup.invRev u0, ?_⟩
    rw [List.append_nil] at hYe
    rw [hYe, ← FreeGroup.invRev_append, ← hXe, FreeGroup.invRev_invRev]
  have hvs : FreeGroup.IsReduced (v0 ++ s) :=
    hps.infix ⟨FreeGroup.invRev h, [], by rw [hYe]; simp⟩
  rw [hv]
  refine ⟨?_, hr.append_overlap hvs hv0⟩
  rw [← FreeGroup.mul_mk, ← mul_assoc, hm, FreeGroup.mul_mk]

end Counting
