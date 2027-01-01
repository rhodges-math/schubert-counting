module

public import SchubertCounting.Paper.CountingSpecCoefficient

/-! # Coefficient specialization as `τ → +∞`

Lemma 5.13 (ii), and the lemma in full. For `f ∈ 𝕀[q]`, the terms of `f` whose coefficients
survive in `K_sp` keep the value `α · γ`, while the others have value
`τ ord(c_α) + α · γ → +∞`.

* `eventually_specGauss_poly`, `eventually_le_specGauss_poly`: the polynomial case.
* `coefficient_limit`: **Lemma 5.13 (ii)**.
* `coefficient_specialization`: **Lemma 5.13**.
-/

@[expose] public section

namespace Counting.Spec

open Set Finset MvPolynomial GaussSeries Filter

noncomputable section

variable {𝕀 : Type*} [CommRing 𝕀] {K : Type*} [Field K] [Algebra 𝕀 K] [IsFractionRing 𝕀 K]
  {Ksp : Type*} [Field Ksp] {φ : 𝕀 →+* Ksp} {σ : Type*} [Fintype σ]
  {ord : AddValuation K (WithTop ℝ)}

/-- The hypothesis of Lemma 5.13 on `ord`: `ord(c) = 0` if `c̄ ≠ 0` and `ord(c) > 0` if
`c̄ = 0`, for nonzero `c ∈ 𝕀`. -/
def OrdSeparates (φ : 𝕀 →+* Ksp) (ord : AddValuation K (WithTop ℝ)) : Prop :=
  ∀ c : 𝕀, c ≠ 0 → (φ c ≠ 0 → ord (algebraMap 𝕀 K c) = 0) ∧
    (φ c = 0 → 0 < ord (algebraMap 𝕀 K c))

omit [Fintype σ] in
private theorem coeff_ne_zero {F : MvPolynomial σ 𝕀} {m : σ →₀ ℕ} (hm : m ∈ F.support) :
    algebraMap 𝕀 K (F.coeff m) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective 𝕀 K)).mpr (mem_support_iff.mp hm)

omit [Fintype σ] in
private theorem val0_nonneg (hord : OrdSeparates φ ord) {F : MvPolynomial σ 𝕀} {m : σ →₀ ℕ}
    (hm : m ∈ F.support) : 0 ≤ val0 ord (algebraMap 𝕀 K (F.coeff m)) := by
  have hc := mem_support_iff.mp hm
  by_cases h : φ (F.coeff m) = 0
  · have hp := (hord _ hc).2 h
    rw [← coe_val0 ord (coeff_ne_zero hm)] at hp
    exact (WithTop.coe_pos.mp hp).le
  · rw [val0, (hord _ hc).1 h]
    rfl

omit [Fintype σ] in
/-- The term of `m` in `ν_τ(f)` for `f ∈ 𝕀[q]` and `τ ≥ 0`. -/
private theorem term_eq {τ : ℝ} (hτ : 0 ≤ τ) (γ : σ → ℝ) {F : MvPolynomial σ 𝕀}
    {m : σ →₀ ℕ} (hm : m ∈ F.support) :
    weightedTerm (scaledValuation ord τ) (gaussCosts γ) (F.map (algebraMap 𝕀 K)) m =
      ↑(τ * val0 ord (algebraMap 𝕀 K (F.coeff m)) + gaussCosts γ m) := by
  rw [weightedTerm, coeff_map, scaledValuation_apply ord hτ (coeff_ne_zero hm)]
  rfl

omit [Fintype σ] in
/-- A term with a coefficient that does not survive has value at least `B` once
`τ ≥ |B - α · γ| / ord(c_α)`. -/
private theorem le_term (hord : OrdSeparates φ ord) (γ : σ → ℝ) {F : MvPolynomial σ 𝕀}
    {m : σ →₀ ℕ} (hm : m ∈ F.support) (h0 : φ (F.coeff m) = 0) (B : ℝ) {τ : ℝ}
    (hτ : |B - gaussCosts γ m| / val0 ord (algebraMap 𝕀 K (F.coeff m)) ≤ τ) :
    (B : WithTop ℝ) ≤
      weightedTerm (scaledValuation ord τ) (gaussCosts γ) (F.map (algebraMap 𝕀 K)) m := by
  have hp := (hord _ (mem_support_iff.mp hm)).2 h0
  rw [← coe_val0 ord (coeff_ne_zero hm)] at hp
  have ho := WithTop.coe_pos.mp hp
  have hτ0 : 0 ≤ τ := (div_nonneg (abs_nonneg _) ho.le).trans hτ
  rw [term_eq hτ0 γ hm, WithTop.coe_le_coe]
  rw [div_le_iff₀ ho] at hτ
  linarith [le_abs_self (B - gaussCosts γ m)]

omit [Fintype σ] in
private theorem bound_le (hord : OrdSeparates φ ord) (γ : σ → ℝ) (F : MvPolynomial σ 𝕀) (B : ℝ)
    {m : σ →₀ ℕ} (hm : m ∈ F.support) :
    |B - gaussCosts γ m| / val0 ord (algebraMap 𝕀 K (F.coeff m)) ≤
      ∑ m' ∈ F.support, |B - gaussCosts γ m'| / val0 ord (algebraMap 𝕀 K (F.coeff m')) :=
  Finset.single_le_sum (f := fun m' => |B - gaussCosts γ m'| /
    val0 ord (algebraMap 𝕀 K (F.coeff m'))) (fun _ hm' =>
      div_nonneg (abs_nonneg _) (val0_nonneg hord hm')) hm

/-- **Polynomial case of Lemma 5.13 (ii), `f̄ ≠ 0`.** `ν_τ(f) = ν_sp(f̄)` for all large `τ`. -/
theorem eventually_specGauss_poly (hord : OrdSeparates φ ord) (γ : σ → ℝ)
    (F : MvPolynomial σ 𝕀) (hF : F.map φ ≠ 0) :
    ∃ τ₀ : ℝ, ∀ τ ≥ τ₀, specGauss ord γ τ (genFrac K σ F) = trivialGauss γ (spFrac φ σ F) := by
  have hne := support_nonempty.mpr hF
  let M := (F.map φ).support.inf' hne (gaussCosts γ)
  obtain ⟨m₀, hm₀, hM⟩ := (F.map φ).support.exists_mem_eq_inf' hne (gaussCosts γ)
  have hsp : trivialGauss γ (spFrac φ σ F) = ↑M := by
    rw [spFrac, RingHom.comp_apply, trivialGauss_algebraMap]
    exact (Finset.coe_inf' hne _).symm
  have hm₀' : φ (F.coeff m₀) ≠ 0 := by rw [← coeff_map]; exact mem_support_iff.mp hm₀
  have hm₀F : m₀ ∈ F.support := mem_support_iff.mpr fun h => hm₀' (by rw [h, map_zero])
  let τ₀ := ∑ m ∈ F.support, |M - gaussCosts γ m| / val0 ord (algebraMap 𝕀 K (F.coeff m))
  have hτ₀ : 0 ≤ τ₀ :=
    Finset.sum_nonneg fun m hm => div_nonneg (abs_nonneg _) (val0_nonneg hord hm)
  refine ⟨τ₀, fun τ hτ => ?_⟩
  have hτ0 : 0 ≤ τ := hτ₀.trans hτ
  rw [hsp, specGauss, genFrac, RingHom.comp_apply, weightedGaussFrac_algebraMap]
  apply le_antisymm
  · refine (weightedGauss_le_term _ _ _ m₀).trans_eq ?_
    rw [term_eq hτ0 γ hm₀F, val0, (hord _ (mem_support_iff.mp hm₀F)).1 hm₀']
    change ((τ * (0 : ℝ) + gaussCosts γ m₀ : ℝ) : WithTop ℝ) =
      ↑((F.map φ).support.inf' hne (gaussCosts γ))
    rw [hM, mul_zero, zero_add]
  · rw [le_weightedGauss_iff]
    intro m
    by_cases hm : m ∈ F.support
    · by_cases h0 : φ (F.coeff m) = 0
      · exact le_term hord γ hm h0 M ((bound_le hord γ F M hm).trans hτ)
      · rw [term_eq hτ0 γ hm, val0, (hord _ (mem_support_iff.mp hm)).1 h0, WithTop.coe_le_coe]
        have hmφ : m ∈ (F.map φ).support := by rw [mem_support_iff, coeff_map]; exact h0
        simpa using Finset.inf'_le (gaussCosts γ) hmφ
    · rw [weightedTerm, coeff_map, notMem_support_iff.mp hm, map_zero, AddValuation.map_zero,
        top_add]
      exact le_top

/-- **Polynomial case of Lemma 5.13 (ii), `f̄ = 0`.** `ν_τ(f) → +∞`. -/
theorem eventually_le_specGauss_poly (hord : OrdSeparates φ ord) (γ : σ → ℝ)
    (F : MvPolynomial σ 𝕀) (hF : F.map φ = 0) (B : ℝ) :
    ∀ᶠ τ in atTop, (B : WithTop ℝ) ≤ specGauss ord γ τ (genFrac K σ F) := by
  filter_upwards [eventually_ge_atTop (∑ m ∈ F.support,
    |B - gaussCosts γ m| / val0 ord (algebraMap 𝕀 K (F.coeff m)))] with τ hτ
  rw [specGauss, genFrac, RingHom.comp_apply, weightedGaussFrac_algebraMap, le_weightedGauss_iff]
  intro m
  by_cases hm : m ∈ F.support
  · have h0 : φ (F.coeff m) = 0 := by
      have h := congrArg (fun P => P.coeff m) hF
      simp only [coeff_map] at h
      exact h
    exact le_term hord γ hm h0 B ((bound_le hord γ F B hm).trans hτ)
  · rw [weightedTerm, coeff_map, notMem_support_iff.mp hm, map_zero, AddValuation.map_zero,
      top_add]
    exact le_top

private theorem le_sub_of_le {x : WithTop ℝ} {B M : ℝ} (h : ((B + M : ℝ) : WithTop ℝ) ≤ x) :
    (B : WithTop ℝ) ≤ x - ↑M := by
  cases x using WithTop.recTopCoe
  · exact le_top
  · rw [← WithTop.LinearOrderedAddCommGroup.coe_sub, WithTop.coe_le_coe]
    rw [WithTop.coe_le_coe] at h
    linarith

/-- **Lemma 5.13 (ii).** Let `f ∈ 𝒪_sp`. If `f̄ ≠ 0`, then `ν_τ(f) = ν_sp(f̄)` for all
sufficiently large `τ`. If `f̄ = 0`, then `ν_τ(f) → +∞` as `τ → +∞`. -/
theorem coefficient_limit (hord : OrdSeparates φ ord) (γ : σ → ℝ) (f : specRing K φ σ) :
    (specMap K φ σ f ≠ 0 → ∃ τ₀ : ℝ, ∀ τ ≥ τ₀,
      specGauss ord γ τ f = trivialGauss γ (specMap K φ σ f)) ∧
    (specMap K φ σ f = 0 → ∀ B : ℝ, ∀ᶠ τ in atTop, (B : WithTop ℝ) ≤ specGauss ord γ τ f) := by
  obtain ⟨f₁, f₂, hf₂, hx⟩ := specRing_rep K φ σ f
  have hsp := specMap_eq hf₂ hx
  have h₂ := spFrac_ne_zero φ σ hf₂
  obtain ⟨τ₂, hτ₂⟩ := eventually_specGauss_poly hord γ f₂ hf₂
  have hfin : trivialGauss γ (spFrac φ σ f₂) ≠ ⊤ := (trivialGauss γ).ne_top_iff.mpr h₂
  refine ⟨fun hne => ?_, fun h0 B => ?_⟩
  · have h₁ : f₁.map φ ≠ 0 := by
      intro h
      apply hne
      rw [hsp, spFrac, RingHom.comp_apply, h, map_zero, zero_div]
    obtain ⟨τ₁, hτ₁⟩ := eventually_specGauss_poly hord γ f₁ h₁
    refine ⟨max τ₁ τ₂, fun τ hτ => ?_⟩
    rw [hx, AddValuation.map_div, hτ₁ τ (le_of_max_le_left hτ), hτ₂ τ (le_of_max_le_right hτ),
      hsp, AddValuation.map_div]
  · have h₁ : f₁.map φ = 0 := by
      rw [hsp, div_eq_zero_iff, or_iff_left h₂, spFrac, RingHom.comp_apply,
        map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h0
      exact h0
    let M := val0 (trivialGauss γ) (spFrac φ σ f₂)
    have hM : trivialGauss γ (spFrac φ σ f₂) = ↑M := (coe_val0 _ h₂).symm
    filter_upwards [eventually_le_specGauss_poly hord γ f₁ h₁ (B + M), eventually_ge_atTop τ₂]
      with τ hτ hτ'
    rw [hx, AddValuation.map_div, hτ₂ τ hτ', hM]
    exact le_sub_of_le hτ

/-- **Lemma 5.13.** (i) For every nonzero `f ∈ K_gen(q)`, `τ ↦ ν_τ(f)` is continuous and
piecewise affine with finitely many pieces on `[0, ∞)`. (ii) For `f ∈ 𝒪_sp`, if `f̄ ≠ 0` then
`ν_τ(f) = ν_sp(f̄)` for all large `τ`, and if `f̄ = 0` then `ν_τ(f) → +∞`. -/
theorem coefficient_specialization (ord : AddValuation K (WithTop ℝ))
    (hord : OrdSeparates φ ord) (γ : σ → ℝ) :
    (∀ f : FractionRing (MvPolynomial σ K), f ≠ 0 →
      PiecewiseAffineOn (Ici 0) fun τ => val0 (specGauss ord γ τ) f) ∧
    ∀ f : specRing K φ σ,
      (specMap K φ σ f ≠ 0 → ∃ τ₀ : ℝ, ∀ τ ≥ τ₀,
        specGauss ord γ τ f = trivialGauss γ (specMap K φ σ f)) ∧
      (specMap K φ σ f = 0 → ∀ B : ℝ, ∀ᶠ τ in atTop, (B : WithTop ℝ) ≤ specGauss ord γ τ f) :=
  ⟨fun _ hf => coefficient_affine ord γ hf, coefficient_limit hord γ⟩

end

end Counting.Spec
