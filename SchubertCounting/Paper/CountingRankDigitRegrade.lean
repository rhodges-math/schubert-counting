module

public import SchubertCounting.Paper.CountingRankLatBasic

/-!
# Regrading series at costs by the primary value (for the weight-change bounds)

For costs `a`, the series ring `𝕜((F))` ordered at costs `a` (primary value `ρ_a` first, then
the Magnus order) maps into the Laurent series `𝕜((F))((π))` over the Magnus-ordered series ring:
the part of a series of primary value `j` becomes the coefficient of `π^j`. This is a ring
homomorphism (`regrade a`), since `ρ_a` is additive, and it sends the letter `U_i` to
`π^{a_i} U_i`. It realizes the substitution of the letters `π^{a_i} U_i` used to define `φ_a`
in the weight substitution `φ_a(f) = f((π^{a_i} U_i)_i)`, and gives, together with the rank
formula for affine pencils (which does not involve the costs), that a system
affine in the signed letters which is invertible at one list of costs is invertible at every list of
costs.

* `levelPart a f j`: the part of `f` of primary value `j`, as a Magnus-ordered series;
* `regrade a : SeriesField k ι a →+* Laur (SeriesField k ι 0)`;
* `regrade_U`, `regrade_algebraMap`: its values on the letters and the constants.
-/

@[expose] public section

namespace Counting

namespace CostChange

open SkewFields Function

variable {k : Type*} [Field k] {ι : Type*}

/-- At zero costs the primary value is trivial. -/
theorem rho_zero_costs (g : FreeGroup ι) : rho (0 : ι → ℤ) g = 0 := by
  have : primaryValue (0 : ι → ℤ) = 1 := FreeGroup.ext_hom _ _ fun i => by simp [primaryValue]
  simp [rho, this]

/-- `ρ_a(x⁻¹ w) = ρ_a(w) - ρ_a(x)`. -/
theorem rho_inv_mul (a : ι → ℤ) (x w : FreeGroup ι) : rho a (x⁻¹ * w) = rho a w - rho a x := by
  have := rho_mul a x (x⁻¹ * w)
  rw [mul_inv_cancel_left] at this
  omega

variable [LinearOrder ι] [WellFoundedLT ι]

/-- The identification of the group at costs `a` with the Magnus-ordered group. -/
def toZero (a : ι → ℤ) (g : CostGroup ι a) : CostGroup ι 0 :=
  CostGroup.ofFreeGroup 0 (CostGroup.toFreeGroup g)

/-- The identification of the Magnus-ordered group with the group at costs `a`. -/
def ofZero (a : ι → ℤ) (g : CostGroup ι 0) : CostGroup ι a :=
  CostGroup.ofFreeGroup a (CostGroup.toFreeGroup g)

/-- The primary value is monotone for the order at costs `a`. -/
theorem rho_mono {a : ι → ℤ} {g h : CostGroup ι a} (hgh : g ≤ h) :
    rho a (CostGroup.toFreeGroup g) ≤ rho a (CostGroup.toFreeGroup h) := by
  rcases hgh.lt_or_eq with h1 | rfl
  · rcases (CostGroup.lt_iff g h).mp h1 with h2 | ⟨h2, -⟩
    · exact h2.le
    · exact h2.le
  · exact le_rfl

/-- Between elements of equal primary value, the order at costs `a` is the Magnus order. -/
theorem le_iff_of_rho_eq {a : ι → ℤ} {g h : CostGroup ι a}
    (hr : rho a (CostGroup.toFreeGroup g) = rho a (CostGroup.toFreeGroup h)) :
    g ≤ h ↔ toZero a g ≤ toZero a h := by
  have e1 : ∀ x : CostGroup ι a, CostGroup.toFreeGroup (toZero a x) = CostGroup.toFreeGroup x :=
    fun _ => rfl
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, CostGroup.lt_iff, CostGroup.lt_iff, e1, e1,
    rho_zero_costs, rho_zero_costs, hr]
  simp only [lt_irrefl, false_or, true_and]
  exact Iff.rfl

/-- The part of a series at costs `a` of primary value `j`, as a Magnus-ordered series. -/
noncomputable def levelPart (a : ι → ℤ) (f : SeriesField k ι a) (j : ℤ) : SeriesField k ι 0 where
  coeff w := if rho a (CostGroup.toFreeGroup w) = j then f.coeff (ofZero a w) else 0
  isPWO_support' := by
    rw [Set.IsPWO, Set.partiallyWellOrderedOn_iff_exists_lt]
    intro s hs
    have hs' : ∀ n, rho a (CostGroup.toFreeGroup (s n)) = j ∧ f.coeff (ofZero a (s n)) ≠ 0 :=
      fun n => by
        have := hs n
        simp only [mem_support, ne_eq, ite_eq_right_iff, not_forall] at this
        obtain ⟨h1, h2⟩ := this
        exact ⟨h1, h2⟩
    obtain ⟨m, n, hmn, hle⟩ := (Set.partiallyWellOrderedOn_iff_exists_lt.mp f.isPWO_support)
      (fun n => ofZero a (s n)) fun n => (hs' n).2
    refine ⟨m, n, hmn, ?_⟩
    have hr : rho a (CostGroup.toFreeGroup (ofZero a (s m))) =
        rho a (CostGroup.toFreeGroup (ofZero a (s n))) := ((hs' m).1.trans (hs' n).1.symm)
    exact (le_iff_of_rho_eq hr).mp hle

/-- Coefficients of a level part. -/
theorem coeff_levelPart (a : ι → ℤ) (f : SeriesField k ι a) (j : ℤ) (w : CostGroup ι 0) :
    (levelPart a f j).coeff w =
      if rho a (CostGroup.toFreeGroup w) = j then f.coeff (ofZero a w) else 0 := rfl

/-- The regrading of a series at costs `a`, as a function. -/
noncomputable def regradeFun (a : ι → ℤ) (f : SeriesField k ι a) : Laur (SeriesField k ι 0) where
  coeff j := levelPart a f (Multiplicative.toAdd j)
  isPWO_support' := by
    refine (f.isPWO_support.image_of_monotoneOn
      (f := fun g => Multiplicative.ofAdd (rho a (CostGroup.toFreeGroup g))) ?_).mono ?_
    · intro g _ h _ hgh
      exact Multiplicative.ofAdd_le.mpr (rho_mono hgh)
    · intro j hj
      have : ∃ w, (levelPart a f (Multiplicative.toAdd j)).coeff w ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hj (MNSeries.ext (funext hc))
      obtain ⟨w, hw⟩ := this
      rw [coeff_levelPart] at hw
      by_cases hr : rho a (CostGroup.toFreeGroup w) = Multiplicative.toAdd j
      · rw [ite_eq_left hr] at hw
        exact ⟨ofZero a w, hw, by
          show Multiplicative.ofAdd (rho a (CostGroup.toFreeGroup w)) = j
          rw [hr, ofAdd_toAdd]⟩
      · exact absurd (ite_eq_right hr) hw

/-- Coefficients of the regrading. -/
theorem coeff_coeff_regradeFun (a : ι → ℤ) (f : SeriesField k ι a) (j : Multiplicative ℤ)
    (w : CostGroup ι 0) : ((regradeFun a f).coeff j).coeff w =
      if rho a (CostGroup.toFreeGroup w) = Multiplicative.toAdd j then f.coeff (ofZero a w)
      else 0 := rfl

/-- The coefficient of a finite sum of series. -/
theorem coeff_finsum {G R α : Type*} [LinearOrder G] [AddCommGroup R] (F : α → MNSeries G R)
    (hF : (support F).Finite) (g : G) : (∑ᶠ i, F i).coeff g = ∑ᶠ i, (F i).coeff g :=
  (MNSeries.coeffHom g).map_finsum hF

/-- The regrading is multiplicative. -/
theorem regradeFun_mul (a : ι → ℤ) (f g : SeriesField k ι a) :
    regradeFun a (f * g) = regradeFun a f * regradeFun a g := by
  ext j w
  rw [coeff_coeff_regradeFun, MNSeries.coeff_mul f g, MNSeries.coeff_mul (regradeFun a f),
    coeff_finsum _ (MNSeries.finite_mulTerms (regradeFun a f) (regradeFun a g) j)]
  simp only [MNSeries.coeff_mul, coeff_coeff_regradeFun]
  rw [finsum_comm_of_finite]
  swap
  · refine ((MNSeries.finite_mulTerms f g (ofZero a w)).image fun x =>
      ((Multiplicative.ofAdd (rho a (CostGroup.toFreeGroup x)) : Multiplicative ℤ),
        toZero a x)).subset ?_
    rintro ⟨i, x⟩ hx
    simp only [mem_support, uncurry_apply_pair, ne_eq] at hx
    refine ⟨ofZero a x, ?_, ?_⟩
    · intro h0
      apply hx
      by_cases h1 : rho a (CostGroup.toFreeGroup x) = Multiplicative.toAdd i
      · rw [ite_eq_left h1]
        by_cases h2 : rho a (CostGroup.toFreeGroup (x⁻¹ * w)) =
            Multiplicative.toAdd (i⁻¹ * j)
        · rw [ite_eq_left h2]; exact h0
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · by_cases h1 : rho a (CostGroup.toFreeGroup x) = Multiplicative.toAdd i
      · simp only [Prod.mk.injEq]
        exact ⟨by
          show Multiplicative.ofAdd (rho a (CostGroup.toFreeGroup x)) = i
          rw [h1, ofAdd_toAdd], rfl⟩
      · exact absurd (by rw [ite_eq_right h1, zero_mul]) hx
  have hterm : ∀ x : CostGroup ι 0, (∑ᶠ i : Multiplicative ℤ,
      (if rho a (CostGroup.toFreeGroup x) = Multiplicative.toAdd i then f.coeff (ofZero a x)
        else 0) *
      (if rho a (CostGroup.toFreeGroup (x⁻¹ * w)) = Multiplicative.toAdd (i⁻¹ * j) then
        g.coeff (ofZero a (x⁻¹ * w)) else 0)) =
      if rho a (CostGroup.toFreeGroup w) = Multiplicative.toAdd j then
        f.coeff (ofZero a x) * g.coeff (ofZero a (x⁻¹ * w)) else 0 := by
    intro x
    rw [finsum_eq_single _ (Multiplicative.ofAdd (rho a (CostGroup.toFreeGroup x))) (fun i hi => by
      rw [ite_eq_right (fun h => hi (by rw [h]; rfl)), zero_mul])]
    simp only [toAdd_ofAdd, ite_true, toAdd_mul, toAdd_inv]
    have hr := rho_inv_mul a (CostGroup.toFreeGroup x) (CostGroup.toFreeGroup w)
    have hr' : rho a (CostGroup.toFreeGroup (x⁻¹ * w)) =
        rho a (CostGroup.toFreeGroup w) - rho a (CostGroup.toFreeGroup x) := hr
    by_cases hw : rho a (CostGroup.toFreeGroup w) = Multiplicative.toAdd j
    · rw [ite_eq_left hw, ite_eq_left (by omega)]
    · rw [ite_eq_right hw, ite_eq_right (by omega), mul_zero]
  rw [finsum_congr hterm]
  by_cases hw : rho a (CostGroup.toFreeGroup w) = Multiplicative.toAdd j
  · rw [ite_eq_left hw]
    simp only [ite_eq_left hw]
    rfl
  · rw [ite_eq_right hw]
    simp only [ite_eq_right hw, finsum_zero]

/-- **The regrading homomorphism** `𝕜((F))` at costs `a` `→ 𝕜((F))((π))`, Magnus order. -/
noncomputable def regrade (a : ι → ℤ) : SeriesField k ι a →+* Laur (SeriesField k ι 0) where
  toFun := regradeFun a
  map_one' := by
    ext j w
    rw [coeff_coeff_regradeFun, MNSeries.coeff_one (G := CostGroup ι a) (R := k),
      MNSeries.coeff_one (G := Multiplicative ℤ)]
    by_cases hj : j = 1
    · rw [ite_eq_left hj, MNSeries.coeff_one (G := CostGroup ι 0)]
      by_cases hw : w = 1
      · rw [ite_eq_left (show ofZero a w = (1 : CostGroup ι a) from hw),
            ite_eq_left hw, ite_eq_left]
        rw [hw, hj]; simp [rho]
      · rw [ite_eq_right (show ¬ ofZero a w = (1 : CostGroup ι a) from hw), ite_eq_right hw]
        split_ifs <;> rfl
    · rw [ite_eq_right hj, MNSeries.coeff_zero]
      by_cases hw : w = 1
      · rw [ite_eq_right]
        intro h; apply hj; rw [← ofAdd_toAdd j, ← h, hw]; simp [rho]
      · rw [ite_eq_right (show ¬ ofZero a w = (1 : CostGroup ι a) from hw)]; split_ifs <;> rfl
  map_mul' := regradeFun_mul a
  map_zero' := by ext j w; rw [coeff_coeff_regradeFun]; simp
  map_add' f g := by
    ext j w
    simp only [MNSeries.coeff_add, coeff_coeff_regradeFun]
    split_ifs <;> simp

/-- The regrading on series, by coefficients. -/
theorem regrade_apply (a : ι → ℤ) (f : SeriesField k ι a) : regrade a f = regradeFun a f := rfl

/-- The letter `U_i` at costs `a` regrades to `π^{a_i} U_i`. -/
theorem regrade_U (a : ι → ℤ) (i : ι) :
    regrade a (SeriesField.U (k := k) a i) =
      piPow (a i) * MNSeries.C (SeriesField.U (k := k) 0 i) := by
  have hp : (piPow (a i) : Laur (SeriesField k ι 0)) * MNSeries.C (SeriesField.U (k := k) 0 i) =
      MNSeries.single (Multiplicative.ofAdd (a i)) (SeriesField.U (k := k) 0 i) := by
    rw [piPow, MNSeries.C_apply, MNSeries.single_mul_single, one_mul, mul_one]
  rw [hp]
  ext j w
  rw [regrade_apply, coeff_coeff_regradeFun, MNSeries.coeff_single, SeriesField.U,
    MNSeries.of_apply, MNSeries.coeff_single]
  by_cases hj : j = Multiplicative.ofAdd (a i)
  · rw [ite_eq_left hj, SeriesField.U, MNSeries.of_apply, MNSeries.coeff_single]
    by_cases hw : w = CostGroup.ofFreeGroup 0 (FreeGroup.of i)
    · rw [ite_eq_left (show ofZero a w = CostGroup.ofFreeGroup a (FreeGroup.of i) from hw),
          ite_eq_left hw, ite_eq_left]
      rw [hw, hj]
      exact rho_of a i
    · rw [ite_eq_right (show ¬ ofZero a w = CostGroup.ofFreeGroup a (FreeGroup.of i) from hw),
        ite_eq_right hw]
      split_ifs <;> rfl
  · rw [ite_eq_right hj, MNSeries.coeff_zero]
    by_cases hw : w = CostGroup.ofFreeGroup 0 (FreeGroup.of i)
    · rw [ite_eq_left (show ofZero a w = CostGroup.ofFreeGroup a (FreeGroup.of i) from hw),
          ite_eq_right]
      intro h; apply hj; rw [← ofAdd_toAdd j, ← h, hw]
      exact congrArg Multiplicative.ofAdd (rho_of a i)
    · rw [ite_eq_right (show ¬ ofZero a w = CostGroup.ofFreeGroup a (FreeGroup.of i) from hw)]
      split_ifs <;> rfl

/-- Constants regrade to constants. -/
theorem regrade_algebraMap (a : ι → ℤ) (c : k) :
    regrade a (algebraMap k (SeriesField k ι a) c) = MNSeries.C (algebraMap k _ c) := by
  rw [MNSeries.algebraMap_apply, MNSeries.algebraMap_apply, MNSeries.C_apply]
  ext j w
  rw [regrade_apply, coeff_coeff_regradeFun, MNSeries.coeff_single, MNSeries.coeff_single]
  by_cases hj : j = 1
  · rw [ite_eq_left hj, MNSeries.coeff_single]
    by_cases hw : w = 1
    · rw [ite_eq_left (show ofZero a w = (1 : CostGroup ι a) from hw), ite_eq_left hw, ite_eq_left]
      rw [hw, hj]; simp [rho]
    · rw [ite_eq_right (show ¬ ofZero a w = (1 : CostGroup ι a) from hw), ite_eq_right hw]
      split_ifs <;> rfl
  · rw [ite_eq_right hj, MNSeries.coeff_zero]
    by_cases hw : w = 1
    · rw [ite_eq_right]
      intro h; apply hj; rw [← ofAdd_toAdd j, ← h, hw]; simp [rho]
    · rw [ite_eq_right (show ¬ ofZero a w = (1 : CostGroup ι a) from hw)]; split_ifs <;> rfl

end CostChange

end Counting
