module

public import SchubertCounting.Paper.CountingRankOptBound

/-!
# Twisting coefficients by a central character

For a two-sided ordered group `G` and a homomorphism `χ : G →* R` with central values, the map
`∑ f_g [g] ↦ ∑ χ(g) f_g [g]` is a ring endomorphism of `R((G))` (`twistHom`), since the product
coefficient at `a` sums over factorizations `a = x (x⁻¹ a)` and `χ(a) = χ(x) χ(x⁻¹ a)`.

Two instances are used for the homogeneity of the least pair:
* the weight twist `wtTwist a λ` of `K((F))` (Magnus order): the coefficient of `[w]` is
  multiplied by `λ^{ρ_a(w)}`, so `U_i ↦ λ^{a_i} U_i` and constants are fixed; it maps `𝔻_K` into
  itself (`wtTwistD`);
* the substitution `σ_λ` of `𝔻_K((π))` (`substL`): `π ↦ λ^{-1} π` together with
  `U_i ↦ λ^{a_i} U_i` on the coefficients. It fixes the constants and the letters `π^{a_i} U_i`.
-/

@[expose] public section

namespace Counting

open SkewFields

section Generic

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
  {R : Type*} [Ring R]

/-- The coefficients of `f` multiplied by `χ`. -/
def twistCoeff (χ : G →* R) (f : MNSeries G R) : MNSeries G R :=
  ⟨fun g => χ g * f.coeff g, f.isPWO_support.mono fun g hg h0 =>
    Function.mem_support.mp hg (by simp only [h0, mul_zero])⟩

omit [MulLeftMono G] [MulRightMono G] in
/-- The coefficients of `twistCoeff χ f`. -/
theorem coeff_twistCoeff (χ : G →* R) (f : MNSeries G R) (g : G) :
    (twistCoeff χ f).coeff g = χ g * f.coeff g := rfl

/-- **Twisting by a central character** `χ`, a ring endomorphism of `R((G))`. -/
noncomputable def twistHom (χ : G →* R) (hχ : ∀ g r, χ g * r = r * χ g) :
    MNSeries G R →+* MNSeries G R where
  toFun := twistCoeff χ
  map_one' := by
    ext g
    rw [coeff_twistCoeff, MNSeries.coeff_one]
    split_ifs with h
    · rw [h, map_one, mul_one]
    · rw [mul_zero]
  map_mul' f h := by
    ext a
    rw [coeff_twistCoeff, MNSeries.coeff_mul, MNSeries.coeff_mul,
      mul_finsum' _ _ (MNSeries.finite_mulTerms f h a)]
    refine finsum_congr fun x => ?_
    simp only [coeff_twistCoeff]
    have hx : χ a = χ x * χ (x⁻¹ * a) := by rw [← map_mul, mul_inv_cancel_left]
    rw [hx]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc (f.coeff x), ← hχ, mul_assoc]
  map_zero' := by ext g; simp [coeff_twistCoeff]
  map_add' f h := by ext g; simp [coeff_twistCoeff, mul_add]

end Generic

section Weight

variable {K : Type*} [Field K] {r : ℕ}

/-- The character `w ↦ λ^{ρ_a(w)}` of the Magnus-ordered group. -/
noncomputable def wtChar (a : Fin r → ℤ) (lam : Kˣ) : CostGroup (Fin r) 0 →* K :=
  (Units.coeHom K).comp ((zpowersHom Kˣ lam).comp
    ((primaryValue a).comp (CostGroup.toFreeGroup (a := 0)).toMonoidHom))

/-- **The weight twist** of `K((F))`: the coefficient of `[w]` is multiplied by `λ^{ρ_a(w)}`. -/
noncomputable def wtTwist (a : Fin r → ℤ) (lam : Kˣ) :
    SeriesField K (Fin r) 0 →+* SeriesField K (Fin r) 0 :=
  twistHom (wtChar a lam) fun _ _ => mul_comm _ _

/-- The coefficients of the weight twist. -/
theorem coeff_wtTwist (a : Fin r → ℤ) (lam : Kˣ) (f : SeriesField K (Fin r) 0)
    (g : CostGroup (Fin r) 0) :
    (wtTwist a lam f).coeff g = ((lam ^ rho a (CostGroup.toFreeGroup g) : Kˣ) : K) * f.coeff g :=
  rfl

/-- The weight twist fixes the constants. -/
theorem wtTwist_algebraMap (a : Fin r → ℤ) (lam : Kˣ) (c : K) :
    wtTwist a lam (algebraMap K _ c) = algebraMap K _ c := by
  ext g
  rw [coeff_wtTwist, MNSeries.algebraMap_apply, MNSeries.coeff_single]
  split_ifs with h
  · subst h
    have : rho a (CostGroup.toFreeGroup (1 : CostGroup (Fin r) 0)) = 0 := by
      rw [map_one]; simp [rho]
    rw [this, zpow_zero, Units.val_one, one_mul]
  · rw [mul_zero]

/-- The weight twist sends `U_i` to `λ^{a_i} U_i`. -/
theorem wtTwist_U (a : Fin r → ℤ) (lam : Kˣ) (i : Fin r) :
    wtTwist a lam (SeriesField.U 0 i) =
      algebraMap K _ ((lam ^ a i : Kˣ) : K) * SeriesField.U 0 i := by
  ext g
  rw [coeff_wtTwist, MNSeries.algebraMap_apply, MNSeries.coeff_single_mul, inv_one, one_mul,
    U_eq_of, MNSeries.of_apply, MNSeries.coeff_single]
  split_ifs with h
  · subst h
    rw [mul_one, mul_one]
    congr 2
    exact rho_of a i
  · rw [mul_zero, mul_zero]

/-- The weight twist maps `𝔻_K` into itself. -/
theorem wtTwist_mem (a : Fin r → ℤ) (lam : Kˣ) {x : SeriesField K (Fin r) 0}
    (hx : x ∈ rationalClosure K (Fin r) 0) : wtTwist a lam x ∈ rationalClosure K (Fin r) 0 := by
  have hle : rationalClosure K (Fin r) 0 ≤
      (rationalClosure K (Fin r) 0).comap (wtTwist a lam) := by
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, Subfield.mem_comap, wtTwist_algebraMap]
      exact Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
    · rw [SetLike.mem_coe, Subfield.mem_comap, wtTwist_U]
      exact mul_mem (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))
        (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
  exact hle hx

/-- The weight twist on `𝔻_K`. -/
noncomputable def wtTwistD (a : Fin r → ℤ) (lam : Kˣ) : SkewD K r →+* SkewD K r :=
  ((wtTwist a lam).comp (rationalClosure K (Fin r) 0).subtype).codRestrict _
    fun x => wtTwist_mem a lam x.2

/-- `wtTwistD` fixes the constants. -/
theorem wtTwistD_constD (a : Fin r → ℤ) (lam : Kˣ) (c : K) :
    wtTwistD a lam (constD K r c) = constD K r c :=
  Subtype.ext (wtTwist_algebraMap a lam c)

/-- `wtTwistD` sends `U_i` to `λ^{a_i} U_i`. -/
theorem wtTwistD_letterD (a : Fin r → ℤ) (lam : Kˣ) (i : Fin r) :
    wtTwistD a lam (letterD K r i) = constD K r ((lam ^ a i : Kˣ) : K) * letterD K r i :=
  Subtype.ext (wtTwist_U a lam i)

/-- Twisting by `λ` and then by `λ⁻¹` is the identity. -/
theorem wtTwistD_inv (a : Fin r → ℤ) (lam : Kˣ) (x : SkewD K r) :
    wtTwistD a lam⁻¹ (wtTwistD a lam x) = x := by
  refine Subtype.ext (MNSeries.coeff_injective (funext fun g => ?_))
  change (wtTwist a lam⁻¹ (wtTwist a lam x.1)).coeff g = x.1.coeff g
  rw [coeff_wtTwist, coeff_wtTwist, ← mul_assoc, ← Units.val_mul, inv_zpow', ← zpow_add,
    neg_add_cancel, zpow_zero, Units.val_one, one_mul]

end Weight

end Counting
