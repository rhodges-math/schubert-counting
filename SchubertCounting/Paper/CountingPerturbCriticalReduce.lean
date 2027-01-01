module

public import SchubertCounting.Paper.CountingPerturbCriticalScale
public import SchubertCounting.Paper.CountingPerturbThirdFlagScale

/-! # The prefix fractions are integral once the scaled prefix fractions reduce to one

The outer argument of the integrality of the third chart for fixed flags. Let `f_{ℓ,I}` be the
prefix fractions of the family `g(B)` (`prefixFrac`). Replacing `b` by `λ b` maps every `f_{ℓ,I}`
to its scaled series (`prefixFrac_scale`). Suppose that, whenever `ν λ > 0` and all scaled
fractions have integral Taylor coefficients, all scaled fractions reduce to one; this is what the
trace step and the comparison of representatives prove. Then all `f_{ℓ,I}` have integral Taylor
coefficients (`prefixFrac_mem_of_unit`): otherwise the critical scale `ε` gives a `λ` with
integral scaled fractions one of which has a coefficient of value `0` in positive degree,
contrary to the choice of `ε`.
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux Matrix MvPowerSeries

section Map

variable {K σ : Type*} [Field K] {n h : ℕ}

/-- **The prefix fractions** `f_{ℓ,I} = det 𝓗_{I,[ℓ]} / det 𝓗(0)_{I,[ℓ]}` for
`𝓗 = U(g)⁻¹ (X ⊗ I_h)`. -/
noncomputable def prefixFrac
    (G : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ K)))
    (Xs : Matrix (Fin n) (Fin n) K) {ℓ : ℕ} (hℓ : ℓ ≤ n) (I : Fin ℓ → Fin n) : MvPowerSeries σ K :=
  C (constantCoeff (prefixDet (reprH G (Xs.map scalarBlk)) hℓ I))⁻¹ *
    prefixDet (reprH G (Xs.map scalarBlk)) hℓ I

/-- Prefix determinants commute with ring homomorphisms. -/
theorem prefixDet_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (H : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) {ℓ : ℕ} (hℓ : ℓ ≤ n)
    (I : Fin ℓ → Fin n) : prefixDet (H.map φ.mapMatrix) hℓ I = φ (prefixDet H hℓ I) := by
  rw [prefixDet, prefixDet, RingHom.map_det]
  rfl

/-- **The prefix fractions commute with ring maps of power series fixing the constants.** -/
theorem prefixFrac_map (φ : MvPowerSeries σ K →+* MvPowerSeries σ K)
    (hC : ∀ c : K, φ (C c) = C c) (h0 : ∀ f, constantCoeff (φ f) = constantCoeff f)
    {G U τ V : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ K))}
    (hf : IsFactor G U τ V) (Xs : Matrix (Fin n) (Fin n) K) {ℓ : ℕ} (hℓ : ℓ ≤ n)
    (I : Fin ℓ → Fin n) :
    prefixFrac (G.map φ.mapMatrix) Xs hℓ I = φ (prefixFrac G Xs hℓ I) := by
  have hX : (Xs.map (scalarBlk (h := h) (σ := σ))).map φ.mapMatrix = Xs.map scalarBlk := by
    refine Matrix.ext fun r c => Matrix.ext fun x y => ?_
    by_cases hxy : x = y <;> simp [scalarBlk, hxy, hC]
  have hH := reprH_map φ.mapMatrix hf (Xs.map scalarBlk)
  rw [hX] at hH
  rw [prefixFrac, prefixFrac, ← hH, prefixDet_map, h0, map_mul, hC]

end Map

variable {b n h : ℕ} {σ : Type*} [Fintype σ]

/-- Scaling fixes constants. -/
theorem scaleSeries_C (l c : IterPuiseux b) : scaleSeries l (C c : MvPowerSeries σ _) = C c := by
  classical
  ext m
  rw [coeff_scaleSeries, coeff_C]
  split_ifs with hm
  · subst hm; rw [show (0 : σ →₀ ℕ).degree = 0 from map_zero _, pow_zero, one_mul]
  · rw [mul_zero]

/-- Scaling keeps the constant term. -/
theorem constantCoeff_scaleSeries (l : IterPuiseux b) (f : MvPowerSeries σ (IterPuiseux b)) :
    constantCoeff (scaleSeries l f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_scaleSeries,
    show (0 : σ →₀ ℕ).degree = 0 from map_zero _, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply]

/-- **The substitution `b ↦ λ b` of polynomials and of their Taylor series agree.** -/
theorem coe_scalePoly (l : IterPuiseux b) (p : MvPolynomial σ (IterPuiseux b)) :
    ((scalePoly l p : MvPolynomial σ _) : MvPowerSeries σ _) =
      scaleSeries l (p : MvPowerSeries σ _) := by
  have key : (MvPolynomial.coeToMvPowerSeries.ringHom).comp (scalePoly l).toRingHom =
      (scaleSeries l).comp (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ)) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun s => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
      rw [show scalePoly l (MvPolynomial.C c : MvPolynomial σ _) = MvPolynomial.C c from
        (scalePoly l).commutes c, MvPolynomial.coe_C, scaleSeries_C]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
      rw [show scalePoly l (MvPolynomial.X s : MvPolynomial σ _) =
        MvPolynomial.C l * MvPolynomial.X s by simp [scalePoly]]
      classical
      ext m
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, MvPolynomial.coe_X, coeff_C_mul,
        coeff_scaleSeries, coeff_X]
      split_ifs with hm
      · subst hm
        rw [show (Finsupp.single s 1).degree = 1 by simp, pow_one]
      · rw [mul_zero, mul_zero]
  exact congrArg (fun φ => φ p) key

variable {J : Type*} [Fintype J]

/-- **The scaled family is the image of the family under `b ↦ λ b`.** -/
theorem pertTarget_scaleBlk (T : Matrix (Fin n) (Fin n) (IterPuiseux b)) (l : IterPuiseux b)
    (Bp : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPolynomial (J × Fin h × Fin h)
      (IterPuiseux b))) :
    pertTarget T (coeBlk (scaleBlk l Bp)) =
      (pertTarget T (coeBlk Bp)).map (scaleSeries l).mapMatrix := by
  ext r c x y
  simp only [pertTarget, coeBlk, scaleBlk, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    RingHom.mapMatrix_apply, map_mul, scaleSeries_C, coe_scalePoly]

/-- **The prefix fractions of the scaled family are the scaled prefix fractions.** -/
theorem prefixFrac_scale {T : Matrix (Fin n) (Fin n) (IterPuiseux b)}
    (hT : IsMongeTarget (val b) T)
    {Bp : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPolynomial (J × Fin h × Fin h)
      (IterPuiseux b))}
    (hBi : ∀ r c a b', 0 ≤ gaussVal (val b) (Bp r c a b'))
    (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1) (l : IterPuiseux b)
    (Xs : Matrix (Fin n) (Fin n) (IterPuiseux b)) {ℓ : ℕ} (hℓ : ℓ ≤ n) (I : Fin ℓ → Fin n) :
    prefixFrac (pertTarget T (coeBlk (scaleBlk l Bp))) Xs hℓ I =
      scaleSeries l (prefixFrac (pertTarget T (coeBlk Bp)) Xs hℓ I) ∧
    constantCoeff (prefixDet (reprH (pertTarget T (coeBlk (scaleBlk l Bp))) (Xs.map scalarBlk))
      hℓ I) = constantCoeff (prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk))
        hℓ I) := by
  obtain ⟨U, τ, V, hU, hτ, hV, hfac⟩ :=
    exists_factor_pertTarget hT (coeBlk_int hBi) (coeBlk_const hB0)
  have hf : IsFactor (pertTarget T (coeBlk Bp)) U τ V := ⟨hU, hτ, hV, hfac⟩
  have hX : (Xs.map (scalarBlk (h := h) (σ := J × Fin h × Fin h))).map
      (scaleSeries l).mapMatrix = Xs.map scalarBlk := by
    refine Matrix.ext fun r c => Matrix.ext fun x y => ?_
    by_cases hxy : x = y <;> simp [scalarBlk, hxy, scaleSeries_C]
  rw [pertTarget_scaleBlk]
  refine ⟨prefixFrac_map _ (scaleSeries_C l) (constantCoeff_scaleSeries l) hf Xs hℓ I, ?_⟩
  have hH := reprH_map (scaleSeries l).mapMatrix hf (Xs.map scalarBlk)
  rw [hX] at hH
  rw [← hH, prefixDet_map, constantCoeff_scaleSeries]

/-- **The prefix fractions are integral if the scaled prefix fractions reduce to one** (by
contradiction with the critical scale). -/
theorem prefixFrac_mem_of_unit {T : Matrix (Fin n) (Fin n) (IterPuiseux b)}
    (hT : IsMongeTarget (val b) T)
    {Bp : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPolynomial (J × Fin h × Fin h)
      (IterPuiseux b))}
    (hBi : ∀ r c a b', 0 ≤ gaussVal (val b) (Bp r c a b'))
    (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1)
    (Xs : Matrix (Fin n) (Fin n) (IterPuiseux b))
    (hred : ∀ l : IterPuiseux b, 0 < val b l →
      (∀ ℓ (hℓ : ℓ ≤ n) (I : Fin ℓ → Fin n),
        constantCoeff (prefixDet (reprH (pertTarget T (coeBlk (scaleBlk l Bp)))
          (Xs.map scalarBlk)) hℓ I) ≠ 0 →
        prefixFrac (pertTarget T (coeBlk (scaleBlk l Bp))) Xs hℓ I ∈
          intSeries (val b) (J × Fin h × Fin h)) →
      ∀ ℓ (hℓ : ℓ ≤ n) (I : Fin ℓ → Fin n),
        constantCoeff (prefixDet (reprH (pertTarget T (coeBlk (scaleBlk l Bp)))
          (Xs.map scalarBlk)) hℓ I) ≠ 0 →
        IsPosSeries (val b) (prefixFrac (pertTarget T (coeBlk (scaleBlk l Bp))) Xs hℓ I - 1))
    (ℓ : ℕ) (hℓ : ℓ ≤ n) (I : Fin ℓ → Fin n)
    (h0 : constantCoeff (prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk))
      hℓ I) ≠ 0) :
    prefixFrac (pertTarget T (coeBlk Bp)) Xs hℓ I ∈ intSeries (val b) (J × Fin h × Fin h) := by
  classical
  set G := pertTarget T (coeBlk Bp)
  obtain ⟨U, τ, V, hU, hτ, hV, hfac⟩ :=
    exists_factor_pertTarget hT (coeBlk_int hBi) (coeBlk_const hB0)
  have hrep : reprH G (Xs.map scalarBlk) = Ring.inverse U * Xs.map scalarBlk :=
    reprH_eq ⟨hU, hτ, hV, hfac⟩ _
  -- the index set of the defined fractions
  let c : (ℓ : Fin (n + 1)) → (Fin ℓ → Fin n) → IterPuiseux b := fun ℓ I =>
    constantCoeff (prefixDet (reprH G (Xs.map scalarBlk)) (Nat.lt_succ_iff.1 ℓ.2) I)
  let ι := Σ ℓ : Fin (n + 1), {I : Fin ℓ → Fin n // c ℓ I ≠ 0}
  let f : ι → MvPowerSeries (J × Fin h × Fin h) (IterPuiseux b) := fun i =>
    prefixFrac G Xs (Nat.lt_succ_iff.1 i.1.2) i.2.1
  have hpres : ∀ i : ι, ∃ N D : MvPolynomial (J × Fin h × Fin h) (IterPuiseux b),
      N.coeff 0 = 1 ∧ D.coeff 0 = 1 ∧ 0 ≤ gaussVal (val b) D ∧ f i * D = N := fun i => by
    have h0i : constantCoeff (prefixDet (Ring.inverse U * Xs.map scalarBlk)
        (Nat.lt_succ_iff.1 i.1.2) i.2.1) ≠ 0 := by
      have := i.2.2
      simp only [c, hrep] at this
      exact this
    obtain ⟨N, D, hN, hD, hDi, e⟩ := exists_prefix_presentation hT hBi hB0 hτ hV hfac
      hU.ringInverse.1 hU.ringInverse.2.1 Xs (Nat.lt_succ_iff.1 i.1.2) i.2.1 h0i
    refine ⟨N, D, hN, hD, hDi, ?_⟩
    simp only [f, prefixFrac, hrep]
    exact e
  choose N D hN hD hDi hfND using hpres
  by_contra hbad0
  obtain ⟨l, hl, hint, i, m, hm, hval⟩ := exists_critical_scale f N D hN hD
    (fun i => (coe_mem_intSeries_iff _).2 (hDi i)) hfND
    ⟨⟨⟨ℓ, Nat.lt_succ_of_le hℓ⟩, ⟨I, h0⟩⟩, hbad0⟩
  have hred' := hred l hl (fun ℓ' hℓ' I' h0' => by
    rw [(prefixFrac_scale hT hBi hB0 l Xs hℓ' I').1]
    rw [(prefixFrac_scale hT hBi hB0 l Xs hℓ' I').2] at h0'
    exact hint ⟨⟨ℓ', Nat.lt_succ_of_le hℓ'⟩, ⟨I', h0'⟩⟩)
    i.1 (Nat.lt_succ_iff.1 i.1.2) i.2.1
    (by rw [(prefixFrac_scale hT hBi hB0 l Xs _ _).2]; exact i.2.2)
  rw [(prefixFrac_scale hT hBi hB0 l Xs _ _).1] at hred'
  have hpos := hred' m
  simp only [map_sub, coeff_one, hm, ↓reduceIte, sub_zero] at hpos
  change 0 < val b (coeff m (scaleSeries l (f i))) at hpos
  rw [hval] at hpos
  exact lt_irrefl _ hpos

end Counting
