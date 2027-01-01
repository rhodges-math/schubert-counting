module

public import SchubertCounting.SkewFields.InverseCollect

/-! # The inverse of `I - ∑_ℓ N_ℓ [ℓ]` from the return sums

Let `C_h` solve the stack recursion and put `Z_w = C_* N_{ℓ₁} C_{ℓ₁} ⋯ N_{ℓ_j} C_{ℓ_j}` for a
reduced word `w = ℓ₁ ⋯ ℓ_j` (`SkewFields.LinRep.stackProd`). Splitting `C_{ℓ_j}` by the
recursion gives `Z_w = [w = ε] I + ∑_ℓ Z_{w ℓ⁻¹} N_ℓ`, with `w ℓ⁻¹` reduced
(`SkewFields.LinRep.stackProd_eq`). For a representation with positive cycles the matrix `Z` of
series with coefficients `Z_w` (`SkewFields.LinRep.stackSeries`) therefore satisfies
`Z (I - ∑_ℓ N_ℓ [ℓ]) = I` (`SkewFields.LinRep.stackSeries_mul`).
-/

@[expose] public section

noncomputable section

namespace SkewFields

open Matrix FreeGroup

namespace LinRep

variable {K ι σ : Type*} [Field K] [DecidableEq ι] [Fintype ι] [Fintype σ] [DecidableEq σ]
  (R : LinRep K (ι × Bool) σ)

/-- The product `C_* N_{ℓ₁} C_{ℓ₁} ⋯ N_{ℓ_j} C_{ℓ_j}`. -/
def stackProd (C : Option (ι × Bool) → Matrix σ σ K) (w : Word ι) : Matrix σ σ K :=
  C none * (w.map fun ℓ => R.trans ℓ * C (some ℓ)).prod

omit [DecidableEq ι] [Fintype ι] in
/-- Appending a letter `ℓ` multiplies the product by `N_ℓ C_ℓ`. -/
theorem stackProd_append_singleton (C : Option (ι × Bool) → Matrix σ σ K) (w : Word ι)
    (ℓ : ι × Bool) : R.stackProd C (w ++ [ℓ]) = R.stackProd C w * (R.trans ℓ * C (some ℓ)) := by
  simp [stackProd, List.map_append, List.prod_append, mul_assoc]

omit [DecidableEq ι] [Fintype ι] in
/-- The collected representation between unit vectors has values the entries of the products `Z_w`.
-/
theorem eval_collect (C : Option (ι × Bool) → Matrix σ σ K) (i j : σ) (w : Word ι) :
    (R.collect C (Pi.single i 1) (Pi.single j 1)).eval w = R.stackProd C w i j := by
  simp [eval, collect, mat, stackProd, mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply]

omit [Fintype ι] in
/-- Cancelling a letter against its inverse at the end of a reduced word gives the word. -/
theorem toWord_cancel {w : Word ι} (hw : FreeGroup.IsReduced w) (m : ι × Bool) :
    (FreeGroup.mk (w ++ [m] ++ [letterInv m])).toWord = w := by
  have h₁ : FreeGroup.mk [m, letterInv m] = 1 := mk_loop m [] rfl
  rw [List.append_assoc, ← mul_mk, List.singleton_append, h₁, mul_one, toWord_mk,
    hw.reduce_eq]

omit [Fintype ι] in
/-- A reduced word ending in `ℓ` is its own reduced word. -/
theorem toWord_append_singleton {w : Word ι} {ℓ : ι × Bool}
    (hw : FreeGroup.IsReduced (w ++ [ℓ])) : (FreeGroup.mk (w ++ [ℓ])).toWord = w ++ [ℓ] := by
  rw [toWord_mk, hw.reduce_eq]

/-- The inverse of a letter as a permutation of the letters. -/
def letterInvPerm : Equiv.Perm (ι × Bool) :=
  Function.Involutive.toPerm letterInv letterInv_letterInv

omit [DecidableEq ι] [Fintype ι] [Fintype σ] [DecidableEq σ] in
/-- The permutation `letterInvPerm` inverts letters. -/
theorem letterInvPerm_apply (ℓ : ι × Bool) : letterInvPerm ℓ = letterInv ℓ := rfl

/-- **The recursion for `Z`**: `Z_w = [w = ε] I + ∑_ℓ Z_{w ℓ⁻¹} N_ℓ` for reduced `w`. -/
theorem stackProd_eq {C : Option (ι × Bool) → Matrix σ σ K} (hC : R.stackStep C = C)
    {w : Word ι} (hw : FreeGroup.IsReduced w) :
    R.stackProd C w = (if w = [] then 1 else 0) +
      ∑ ℓ, R.stackProd C (FreeGroup.mk (w ++ [letterInv ℓ])).toWord * R.trans ℓ := by
  have hfix : ∀ h, C h = R.stackStep C h := fun h => (congrFun hC h).symm
  rw [← Equiv.sum_comp letterInvPerm]
  simp only [letterInvPerm_apply, letterInv_letterInv]
  rcases List.eq_nil_or_concat w with rfl | ⟨w₁, m, rfl⟩
  · rw [ite_eq_left rfl, stackProd, List.map_nil, List.prod_nil, mul_one]
    conv_lhs => rw [hfix, stackStep]
    rw [Finset.filter_true_of_mem fun ℓ _ => by simp]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [List.nil_append, toWord_mk, IsReduced.singleton.reduce_eq, stackProd, List.map_singleton,
      List.prod_singleton]
    simp only [mul_assoc]
  · rw [List.concat_eq_append] at hw ⊢
    have hw₁ : FreeGroup.IsReduced w₁ := (isReduced_append_singleton.mp hw).1
    rw [ite_eq_right (by simp), zero_add, stackProd_append_singleton]
    conv_lhs => rw [hfix (some m), stackStep]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (letterInv m)), toWord_cancel hw₁,
      letterInv_letterInv, mul_add, mul_one, mul_add]
    congr 1
    have hfil : Finset.univ.filter (fun ℓ => some m ≠ some (letterInv ℓ)) =
        Finset.univ.erase (letterInv m) := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Option.some.injEq, and_true]
      constructor
      · intro h e; exact h (by rw [e, letterInv_letterInv])
      · intro h e; exact h (by rw [e, letterInv_letterInv])
    rw [hfil, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hne : ℓ ≠ letterInv m := Finset.ne_of_mem_erase hℓ
    have hr : FreeGroup.IsReduced (w₁ ++ [m] ++ [ℓ]) := by
      refine isReduced_append_singleton.mpr ⟨hw, ?_⟩
      rw [List.getLast?_concat]
      intro e
      exact hne (by rw [Option.some.inj e, letterInv_letterInv])
    rw [toWord_append_singleton hr, stackProd_append_singleton, stackProd_append_singleton]
    simp only [mul_assoc]

variable [LinearOrder ι] {a : ι → ℤ}

variable (a) in
/-- The matrix `∑_ℓ N_ℓ [ℓ]` over `k((F))`. -/
def letterMat : Matrix σ σ (SeriesField K ι a) :=
  fun i j => ∑ ℓ, MNSeries.of (wordElt a [ℓ]) * MNSeries.C (R.trans ℓ i j)

/-- The matrix `Z` of series with coefficients `Z_w` at the reduced words `w`. -/
def stackSeries (hc : R.PositiveCycles a) : Matrix σ σ (SeriesField K ι a) :=
  fun i j => (R.collect R.stackMat (Pi.single i 1) (Pi.single j 1)).seriesOf
    (R.positiveCycles_collect hc _ _ _)

/-- The coefficients of `Z` are the entries of the products `Z_w` at reduced words. -/
theorem coeff_stackSeries (hc : R.PositiveCycles a) (i j : σ) (g : CostGroup ι a) :
    (R.stackSeries hc i j).coeff g = R.stackProd R.stackMat ((costProj a).π g).toWord i j :=
  R.eval_collect _ i j _

omit [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
/-- Multiplying on the right by a monomial `[x] c` shifts the coefficients by `x⁻¹` and scales them
by `c`. -/
theorem coeff_mul_of_mul_C (f : SeriesField K ι a) (x g : CostGroup ι a) (c : K) :
    (f * (MNSeries.of x * MNSeries.C c)).coeff g = f.coeff (g * x⁻¹) * c := by
  rw [← mul_assoc, MNSeries.C_apply, MNSeries.coeff_mul_single, inv_one, mul_one,
    MNSeries.coeff_mul_of]

/-- **`Z (I - ∑_ℓ N_ℓ [ℓ]) = I`.** -/
theorem stackSeries_mul (hc : R.PositiveCycles a) :
    R.stackSeries hc * (1 - R.letterMat a) = 1 := by
  rw [mul_sub, mul_one, sub_eq_iff_eq_add]
  refine Matrix.ext fun i j => ?_
  refine MNSeries.coeff_injective (funext fun g => ?_)
  set w := ((costProj a).π g).toWord with hw
  have hred : FreeGroup.IsReduced w := isReduced_toWord
  rw [coeff_stackSeries, Matrix.add_apply, MNSeries.coeff_add,
    R.stackProd_eq (R.stackStep_stackMat hc) hred, Matrix.add_apply]
  congr 1
  · have e : w = [] ↔ g = 1 := by rw [hw, toWord_eq_nil_iff, costProj_π_eq_one]
    by_cases hg : g = 1
    · rw [ite_eq_left (e.mpr hg)]
      by_cases hij : i = j
      · subst hij; rw [one_apply_eq, one_apply_eq, MNSeries.coeff_one, ite_eq_left hg]
      · rw [one_apply_ne hij, one_apply_ne hij, MNSeries.coeff_zero]
    · rw [ite_eq_right (mt e.mp hg), Matrix.zero_apply]
      by_cases hij : i = j
      · subst hij; rw [one_apply_eq, MNSeries.coeff_one, ite_eq_right hg]
      · rw [one_apply_ne hij, MNSeries.coeff_zero]
  · have key : ∀ ℓ, ((costProj a).π (g * (wordElt a [ℓ])⁻¹)).toWord =
        (FreeGroup.mk (w ++ [letterInv ℓ])).toWord := fun ℓ => by
      rw [_root_.map_mul, _root_.map_inv, wordElt, (costProj a).π_σ, ← mul_mk, mk_letterInv, hw,
        mk_toWord]
    rw [Matrix.mul_apply, coeff_finsetSum, Matrix.sum_apply]
    simp only [letterMat, Finset.mul_sum, coeff_finsetSum, coeff_mul_of_mul_C,
      coeff_stackSeries, key]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Matrix.mul_apply]

end LinRep

end SkewFields
