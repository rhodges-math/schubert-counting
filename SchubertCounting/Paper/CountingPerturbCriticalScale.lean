module

public import SchubertCounting.Paper.CountingPerturbTaylor
public import SchubertCounting.Paper.CountingPerturbMatchingInv
public import SchubertCounting.SeriesFields.TowerValuation
public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! # The critical scale

Let `f_i = N_i / D_i` be finitely many power series over `𝔽` presented by polynomials with
constant term `1`, the denominators `D_i` integral. If some `f_i` has a Taylor coefficient of
negative value, then some numerator has a coefficient `c` of negative value in positive total
degree `d_c`. Put `ε = max (-ν c / d_c)` over the nonzero coefficients of positive degree of all
numerators; `ε > 0`. With `λ = s^ε` (`ν λ = ε`), replacing `b` by `λ b` (`scaleSeries`) makes
every numerator integral, every denominator reduce to one, and at least one numerator nonconstant
on reduction. Hence every scaled `f_i` has integral Taylor coefficients and some scaled `f_i` has
a Taylor coefficient of value `0` in positive degree (`exists_critical_scale`). The maximum is a
finite maximum in the value group `ℚ^N` (lexicographic), using only rational multiples.
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux MvPowerSeries

variable {b : ℕ} {σ : Type*} [Fintype σ]

/-- The substitution `b ↦ λ b` of all variables of a power series. -/
noncomputable abbrev scaleSeries (l : IterPuiseux b) :
    MvPowerSeries σ (IterPuiseux b) →+* MvPowerSeries σ (IterPuiseux b) :=
  rescale fun _ => l

/-- The coefficients of `f(λ b)`: `λ^{|m|} f_m`. -/
theorem coeff_scaleSeries (l : IterPuiseux b) (f : MvPowerSeries σ (IterPuiseux b))
    (m : σ →₀ ℕ) : coeff m (scaleSeries l f) = l ^ m.degree * coeff m f := by
  rw [coeff_rescale, Finsupp.prod_fintype _ _ (fun _ => pow_zero l), Finsupp.degree_eq_sum,
    Finset.prod_pow_eq_pow_sum]

/-- The value of a scaled coefficient. -/
theorem val_scale_coeff (l c : IterPuiseux b) (d : ℕ) :
    val b (l ^ d * c) = d • val b l + val b c := by
  rw [AddValuation.map_mul, AddValuation.map_pow]

/-- `d • (d⁻¹ • w) = w` in `ℚ^N`. -/
theorem nsmul_inv_smul {d : ℕ} (hd : d ≠ 0) (w : Fin b → ℚ) :
    d • toLex (((d : ℚ))⁻¹ • w) = toLex w := by
  change toLex (d • ((d : ℚ)⁻¹ • w)) = toLex w
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hd), one_smul]

/-- The value of a nonzero element as a vector. -/
theorem val_eq_coe {x : IterPuiseux b} (hx : x ≠ 0) :
    val b x = ((toLex (valVec b x) : Lex (Fin b → ℚ)) : WithTop (Lex (Fin b → ℚ))) :=
  val_of_ne_zero b hx

omit [Fintype σ] in
/-- A series with constant term `1` whose other coefficients have positive value reduces to `1`;
its inverse is integral and also reduces to `1`. -/
theorem inv_sub_one_pos {u : MvPowerSeries σ (IterPuiseux b)} (hu0 : constantCoeff u = 1)
    (hu : IsPosSeries (val b) (u - 1)) :
    u⁻¹ ∈ intSeries (val b) σ ∧ IsPosSeries (val b) (u⁻¹ - 1) ∧ u⁻¹ * u = 1 := by
  have hui : u ∈ intSeries (val b) σ := by
    have : u = (u - 1) + 1 := by ring
    rw [this]
    exact Subring.add_mem _ hu.mem (one_mem _)
  have hE := inv_mem_intSeries hui (by rw [hu0, AddValuation.map_one])
  have hinv : u⁻¹ * u = 1 :=
    MvPowerSeries.inv_mul_cancel _ (by rw [hu0]; exact one_ne_zero)
  refine ⟨hE, ?_, hinv⟩
  have e : u⁻¹ - 1 = -(u⁻¹ * (u - 1)) := by rw [mul_sub, hinv, mul_one]; ring
  rw [e]
  exact (hu.mul_left hE).neg

/-- **The critical scale.** If some `f_i = N_i / D_i` has a Taylor coefficient of negative value,
there is `λ` of positive value such that every `f_i(λ b)` has integral Taylor coefficients and
some `f_i(λ b)` has a Taylor coefficient of value `0` in positive degree. -/
theorem exists_critical_scale {ι : Type*} [Fintype ι] (f : ι → MvPowerSeries σ (IterPuiseux b))
    (N D : ι → MvPolynomial σ (IterPuiseux b)) (hN0 : ∀ i, (N i).coeff 0 = 1)
    (hD0 : ∀ i, (D i).coeff 0 = 1) (hD : ∀ i, (D i : MvPowerSeries σ _) ∈ intSeries (val b) σ)
    (hf : ∀ i, f i * D i = N i) (hbad : ∃ i, f i ∉ intSeries (val b) σ) :
    ∃ l : IterPuiseux b, 0 < val b l ∧ (∀ i, scaleSeries l (f i) ∈ intSeries (val b) σ) ∧
      ∃ i m, m ≠ 0 ∧ val b (coeff m (scaleSeries l (f i))) = 0 := by
  classical
  -- `f_i = N_i D_i⁻¹`
  have hDc : ∀ i, constantCoeff (D i : MvPowerSeries σ (IterPuiseux b)) = 1 := fun i => by
    rw [constCoeff_coe_poly, hD0]
  have hfe : ∀ i, f i = (N i : MvPowerSeries σ _) * (D i : MvPowerSeries σ _)⁻¹ := fun i => by
    rw [← hf, mul_assoc, MvPowerSeries.mul_inv_cancel _ (by rw [hDc]; exact one_ne_zero),
      mul_one]
  -- a coefficient of negative value
  obtain ⟨i₀, m₀, hneg⟩ : ∃ i m, val b ((N i).coeff m) < 0 := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    obtain ⟨i, hi⟩ := hbad
    refine hi ?_
    rw [hfe]
    refine Subring.mul_mem _ (fun m => ?_) (inv_mem_intSeries (hD i)
      (by rw [hDc, AddValuation.map_one]))
    rw [MvPolynomial.coeff_coe]
    exact hcon i m
  have hm₀ : m₀ ≠ 0 := by
    rintro rfl
    rw [hN0, AddValuation.map_one] at hneg
    exact lt_irrefl _ hneg
  have hc₀ : (N i₀).coeff m₀ ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at hneg
    exact not_top_lt hneg
  -- the candidates `-ν c / d_c`
  set T := Finset.univ.biUnion fun i => (N i).support
  set S := (Finset.univ ×ˢ T).filter fun p : ι × (σ →₀ ℕ) => p.2 ≠ 0 ∧ (N p.1).coeff p.2 ≠ 0
  have hS : ∀ i m, m ≠ 0 → (N i).coeff m ≠ 0 → (i, m) ∈ S := fun i m hm hc => by
    simp only [S, T, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    exact ⟨⟨i, MvPolynomial.mem_support_iff.2 hc⟩, hm, hc⟩
  set g : ι × (σ →₀ ℕ) → Lex (Fin b → ℚ) := fun p =>
    toLex (((p.2.degree : ℕ) : ℚ)⁻¹ • -valVec b ((N p.1).coeff p.2))
  obtain ⟨p, hpS, hmax⟩ := S.exists_max_image g ⟨_, hS i₀ m₀ hm₀ hc₀⟩
  have hd0 : (0 : σ →₀ ℕ).degree = 0 := map_zero _
  have hdeg : ∀ m : σ →₀ ℕ, m ≠ 0 → m.degree ≠ 0 := fun m hm h0 =>
    hm ((Finsupp.degree_eq_zero_iff m).1 h0)
  -- the defining property: `d • g p = -ν c`
  have hgd : ∀ q ∈ S, q.2.degree • g q = toLex (-valVec b ((N q.1).coeff q.2)) := fun q hq =>
    nsmul_inv_smul (hdeg q.2 (Finset.mem_filter.1 hq).2.1) _
  set l := monomial b (ofLex (g p))
  have hl : val b l = ((g p : Lex (Fin b → ℚ)) : WithTop (Lex (Fin b → ℚ))) := by
    rw [val_monomial]; rfl
  -- scaled coefficients of the numerators
  have hkey : ∀ q ∈ S, 0 ≤ val b (l ^ q.2.degree * (N q.1).coeff q.2) := fun q hq => by
    have hc := (Finset.mem_filter.1 hq).2.2
    rw [val_scale_coeff, hl, val_eq_coe hc, ← WithTop.coe_nsmul, ← WithTop.coe_add,
      WithTop.coe_nonneg]
    have := nsmul_le_nsmul_right (hmax q hq) q.2.degree
    rw [hgd q hq] at this
    have e : toLex (-valVec b ((N q.1).coeff q.2)) + toLex (valVec b ((N q.1).coeff q.2)) = 0 :=
      neg_add_cancel _
    rw [← e]
    exact add_le_add this le_rfl
  have hp0 : 0 < g p := by
    have h1 := nsmul_le_nsmul_right (hmax _ (hS i₀ m₀ hm₀ hc₀)) m₀.degree
    rw [hgd _ (hS i₀ m₀ hm₀ hc₀)] at h1
    have h2 : (0 : Lex (Fin b → ℚ)) < toLex (-valVec b ((N i₀).coeff m₀)) := by
      rw [val_eq_coe hc₀, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hneg
      change (0 : Lex (Fin b → ℚ)) < -toLex (valVec b ((N i₀).coeff m₀))
      exact neg_pos.2 hneg
    refine lt_of_not_ge fun hle => ?_
    exact (nsmul_nonpos hle _).not_gt (h2.trans_le h1)
  have hlpos : 0 < val b l := by rw [hl]; exact WithTop.coe_pos.2 hp0
  have hlnn : 0 ≤ val b l := hlpos.le
  -- the scaled numerators are integral
  have hNs : ∀ i, scaleSeries l (N i : MvPowerSeries σ _) ∈ intSeries (val b) σ := fun i m => by
    rw [coeff_scaleSeries, MvPolynomial.coeff_coe]
    by_cases hm : m = 0
    · subst hm; rw [hN0, hd0, pow_zero, one_mul, AddValuation.map_one]
    by_cases hc : (N i).coeff m = 0
    · rw [hc, mul_zero, AddValuation.map_zero]; exact le_top
    exact hkey (i, m) (hS i m hm hc)
  -- the scaled denominators reduce to `1`
  have hDs : ∀ i, IsPosSeries (val b) (scaleSeries l (D i : MvPowerSeries σ _) - 1) :=
    fun i m => by
      rw [map_sub, coeff_scaleSeries, MvPolynomial.coeff_coe]
      by_cases hm : m = 0
      · subst hm
        rw [hD0, hd0, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply, map_one,
          sub_self, AddValuation.map_zero]
        exact LinearOrderedAddCommGroupWithTop.top_pos
      simp only [coeff_one, hm, ↓reduceIte, sub_zero]
      rw [val_scale_coeff]
      have h1 : 0 < m.degree • val b l := nsmul_pos hlpos (hdeg m hm)
      have h2 : 0 ≤ val b ((D i).coeff m) := by
        have := hD i m
        rwa [MvPolynomial.coeff_coe] at this
      exact lt_of_lt_of_le h1 (le_add_of_nonneg_right h2)
  have hDs0 : ∀ i, constantCoeff (scaleSeries l (D i : MvPowerSeries σ _)) = 1 := fun i => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_scaleSeries, hd0, pow_zero,
      one_mul, coeff_zero_eq_constantCoeff_apply, hDc]
  -- the scaled `f_i`
  have hfs : ∀ i, scaleSeries l (f i) = scaleSeries l (N i : MvPowerSeries σ _) *
      (scaleSeries l (D i : MvPowerSeries σ _))⁻¹ := fun i => by
    have e := congrArg (scaleSeries l) (hf i)
    rw [map_mul] at e
    obtain ⟨-, -, hinv⟩ := inv_sub_one_pos (hDs0 i) (hDs i)
    rw [← e, mul_assoc, MvPowerSeries.mul_inv_cancel _ (by rw [hDs0]; exact one_ne_zero),
      mul_one]
  refine ⟨l, hlpos, fun i => ?_, p.1, p.2, (Finset.mem_filter.1 hpS).2.1, ?_⟩
  · rw [hfs]
    exact Subring.mul_mem _ (hNs i) (inv_sub_one_pos (hDs0 i) (hDs i)).1
  · obtain ⟨hE, hE1, -⟩ := inv_sub_one_pos (hDs0 p.1) (hDs p.1)
    have hdiff : IsPosSeries (val b) (scaleSeries l (f p.1) -
        scaleSeries l (N p.1 : MvPowerSeries σ _)) := by
      rw [hfs]
      have e : ∀ x y : MvPowerSeries σ (IterPuiseux b), x * y - x = x * (y - 1) := fun x y => by
        ring
      rw [e]
      exact hE1.mul_left (hNs p.1)
    have h0 : val b (coeff p.2 (scaleSeries l (N p.1 : MvPowerSeries σ _))) = 0 := by
      rw [coeff_scaleSeries, MvPolynomial.coeff_coe, val_scale_coeff, hl,
        val_eq_coe (Finset.mem_filter.1 hpS).2.2, ← WithTop.coe_nsmul, ← WithTop.coe_add,
        hgd p hpS]
      rw [← toLex_add, neg_add_cancel]
      rfl
    have e : coeff p.2 (scaleSeries l (f p.1)) = coeff p.2 (scaleSeries l (N p.1 :
        MvPowerSeries σ _)) + coeff p.2 (scaleSeries l (f p.1) -
          scaleSeries l (N p.1 : MvPowerSeries σ _)) := by
      rw [map_sub]; ring
    rw [e, AddValuation.map_add_eq_of_lt_left _ (h0 ▸ hdiff p.2), h0]

end Counting
