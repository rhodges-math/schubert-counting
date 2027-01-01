module

public import SchubertCounting.Paper.CountingCompletionStrictPhi
public import SchubertCounting.Paper.CountingRankEvalDomainExpr

/-!
# Preimages under `φ_a` of Laurent polynomials with homogeneous coefficients

* `eval_letterL_homog`: if every word of `f ∈ 𝔻` has primary value `t`, every expression for `f`
  has the value `π^t f` at the letters `π^{a_i} U_i`, i.e. `φ_a(f) = π^t f`;
* `exists_eval_letterL`: a Laurent polynomial over `𝔻` whose coefficient of `π^t` has all its
  words of primary value `t` is `φ_a(u)` for some `u ∈ 𝔻`, as the value of one expression.
-/

@[expose] public section

namespace Counting

open SkewFields Polynomial

variable {k : Type} [Field k] {r : ℕ} (a : Fin r → ℤ)

/-- The weight twist of a series whose words all have primary value `t` multiplies it by
`λ^t`. -/
theorem wtTwist_homog {K : Type*} [Field K] (lam : Kˣ) {x : SeriesField K (Fin r) 0} {t : ℤ}
    (hx : ∀ g, x.coeff g ≠ 0 → rho a (CostGroup.toFreeGroup g) = t) :
    wtTwist a lam x = algebraMap K _ ((lam ^ t : Kˣ) : K) * x := by
  ext g
  rw [coeff_wtTwist, MNSeries.algebraMap_apply, MNSeries.coeff_single_mul, inv_one, one_mul]
  by_cases h : x.coeff g = 0
  · rw [h, mul_zero, mul_zero]
  · rw [hx g h]

/-- The constants of `𝔻(λ)`. -/
noncomputable def fracConst (c : k) : CentralFrac (SkewD k r) :=
  fracOf (Polynomial.C (constD k r c))

/-- The letters `λ^{a_i} U_i` of `𝔻(λ)`. -/
noncomputable def fracLetter (i : Fin r) : CentralFrac (SkewD k r) :=
  fracOf X ^ (a i) * fracOf (Polynomial.C (letterD k r i))

/-- `fracSeries` extends `polySeries`. -/
theorem fracSeries_fracOf (p : (SkewD k r)[X]) : fracSeries (fracOf p) = polySeries p :=
  fracLift_fracOf _ _ p

/-- `fracLaur` extends `polyLaur`. -/
theorem fracLaur_fracOf (p : (SkewD k r)[X]) : fracLaur (fracOf p) = polyLaur p :=
  fracLift_fracOf _ _ p

/-- `fracLaur` on constants. -/
theorem fracLaur_const (c : k) : fracLaur (fracConst (r := r) c) = constL k r c := by
  rw [fracConst, fracLaur_fracOf, polyLaur, eval₂RingHom'_apply, eval₂_C]
  rfl

/-- `fracLaur` sends `λ^{a_i} U_i` to `π^{a_i} U_i`. -/
theorem fracLaur_letter (i : Fin r) : fracLaur (fracLetter a i) = letterL k r a i := by
  rw [fracLetter, map_mul, map_zpow₀, fracLaur_fracOf, fracLaur_fracOf, polyLaur,
    eval₂RingHom'_apply, eval₂RingHom'_apply, eval₂_X, eval₂_C, piPow_one_zpow]
  rfl

/-- `fracSeries` on constants. -/
theorem fracSeries_const (c : k) :
    fracSeries (fracConst (r := r) c) = wtTwist a lamL (skewToSer (constD k r c)) := by
  have h : skewToSer (constD k r c) =
      algebraMap (Laurent k) (SeriesField (Laurent k) (Fin r) 0) (algebraMap k _ c) :=
    extendConst_algebraMap 0 c
  rw [fracConst, fracSeries_fracOf, polySeries, eval₂RingHom'_apply, eval₂_C, h,
    wtTwist_algebraMap]

/-- `fracSeries` sends `λ^{a_i} U_i` to the weight twist of `U_i`. -/
theorem fracSeries_letter (i : Fin r) :
    fracSeries (fracLetter a i) = wtTwist a lamL (skewToSer (letterD k r i)) := by
  have h : skewToSer (letterD k r i) = SeriesField.U 0 i := extendConst_U 0 i
  rw [fracLetter, map_mul, map_zpow₀, fracSeries_fracOf, fracSeries_fracOf, polySeries,
    eval₂RingHom'_apply, eval₂RingHom'_apply, eval₂_X, eval₂_C, h, wtTwist_U, ← map_zpow₀,
    Units.val_zpow_eq_zpow_val]

/-- **`φ_a(f) = π^t f`**: if every word of `f ∈ 𝔻` has primary value `t`, every expression for `f`
takes the value `π^t f` at the letters `π^{a_i} U_i`. -/
theorem eval_letterL_homog {t : ℤ} {f : SkewD k r}
    (hf : ∀ g, (f : SeriesField k (Fin r) 0).coeff g ≠ 0 → rho a (CostGroup.toFreeGroup g) = t)
    {e : RatExpr k (Fin r)} (he : e.Eval (constD k r) (letterD k r) f) :
    e.Eval (constL k r) (letterL k r a) (piPow t * MNSeries.C f) := by
  have h1 := (he.map skewToSer).map (wtTwist a (lamL (k := k)))
  have hc : ∀ c, wtTwist a lamL (skewToSer (constD k r c)) = fracSeries (fracConst c) :=
    fun c => (fracSeries_const a c).symm
  have hl : ∀ i, wtTwist a lamL (skewToSer (letterD k r i)) = fracSeries (fracLetter a i) :=
    fun i => (fracSeries_letter a i).symm
  have hv : wtTwist a lamL (skewToSer f) =
      fracSeries (fracOf X ^ t * fracOf (Polynomial.C f)) := by
    rw [wtTwist_homog a lamL (t := t) fun g hg => hf g fun h0 => hg (by
      change algebraMap k (Laurent k) ((f : SeriesField k (Fin r) 0).coeff g) = 0
      rw [h0, map_zero]), map_mul, map_zpow₀,
      fracSeries_fracOf, fracSeries_fracOf, polySeries, eval₂RingHom'_apply,
      eval₂RingHom'_apply, eval₂_X, eval₂_C, ← map_zpow₀, Units.val_zpow_eq_zpow_val]
  simp only [Function.comp_def, hc, hl, hv] at h1
  obtain ⟨x, hx, hxy⟩ := eval_reflect (S := CentralFrac (SkewD k r))
    (T := SeriesField (Laurent k) (Fin r) 0) fracSeries (c := fracConst (r := r))
    (X := fracLetter a) (e := e) h1
  obtain rfl := fracSeries.injective hxy
  have h2 := hx.map fracLaur
  simp only [Function.comp_def, fracLaur_const, fracLaur_letter, map_mul, map_zpow₀,
    fracLaur_fracOf, polyLaur, eval₂RingHom'_apply, eval₂_X, eval₂_C, piPow_one_zpow] at h2
  exact h2

/-- **Homogeneity of the least pair**: a Laurent polynomial over `𝔻` whose coefficient of `π^t`
has all its words of primary value `t` is `φ_a(u)` for some `u ∈ 𝔻`: one expression has the value
`u` at the letters `U_i` and the given series at the letters `π^{a_i} U_i`. -/
theorem exists_eval_letterL_sum {x : Laur (SkewD k r)} (lo hi : ℤ)
    (hx : ∀ t, coeffL x t ≠ 0 → lo ≤ t ∧ t < hi)
    (hw : ∀ t g, ((coeffL x t : SkewD k r) : SeriesField k (Fin r) 0).coeff g ≠ 0 →
      rho a (CostGroup.toFreeGroup g) = t) :
    ∃ e : RatExpr k (Fin r),
      e.Eval (constD k r) (letterD k r) (∑ t ∈ Finset.Ico lo hi, coeffL x t) ∧
        e.Eval (constL k r) (letterL k r a) x := by
  have hsum : x = ∑ t ∈ Finset.Ico lo hi, piPow t * MNSeries.C (coeffL x t) := by
    refine laur_ext fun m => ?_
    rw [coeffL_sum, Finset.sum_eq_single m]
    · simp only [coeffL_piPow_mul, sub_self, coeffL_C, ↓reduceIte]
    · intro t _ htm
      have hne : m - t ≠ 0 := sub_ne_zero.mpr htm.symm
      simp only [coeffL_piPow_mul, coeffL_C, hne, ↓reduceIte]
    · intro hm
      simp only [coeffL_piPow_mul, sub_self, coeffL_C, ↓reduceIte]
      by_contra h0
      exact hm (Finset.mem_Ico.mpr (hx m h0))
  have key : ∀ s : Finset ℤ, ∃ e : RatExpr k (Fin r),
      e.Eval (constD k r) (letterD k r) (∑ t ∈ s, coeffL x t) ∧
        e.Eval (constL k r) (letterL k r a) (∑ t ∈ s, piPow t * MNSeries.C (coeffL x t)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨.const 0, ?_, ?_⟩
      · have h0 := RatExpr.Eval.const (c := constD k r) (X := letterD k r) 0
        simpa only [map_zero, Finset.sum_empty] using h0
      · have h0 := RatExpr.Eval.const (c := constL k r) (X := letterL k r a) 0
        rw [map_zero] at h0
        rwa [Finset.sum_empty]
    | insert t s ht ih =>
      obtain ⟨e, he, he'⟩ := ih
      obtain ⟨e₁, he₁⟩ := exists_eval_skewD (coeffL x t)
      refine ⟨.add e₁ e, ?_, ?_⟩
      · rw [Finset.sum_insert ht]
        exact .add he₁ he
      · rw [Finset.sum_insert ht]
        exact .add (eval_letterL_homog a (hw t) he₁) he'
  obtain ⟨e, he, he'⟩ := key (Finset.Ico lo hi)
  exact ⟨e, he, hsum.symm ▸ he'⟩

/-- The Laurent polynomial is the value of a rational expression whose value at the original
letters is an element of the free skew field. -/
theorem exists_eval_letterL {x : Laur (SkewD k r)} (lo hi : ℤ)
    (hx : ∀ t, coeffL x t ≠ 0 → lo ≤ t ∧ t < hi)
    (hw : ∀ t g, ((coeffL x t : SkewD k r) : SeriesField k (Fin r) 0).coeff g ≠ 0 →
      rho a (CostGroup.toFreeGroup g) = t) :
    ∃ (e : RatExpr k (Fin r)) (u : SkewD k r),
      e.Eval (constD k r) (letterD k r) u ∧ e.Eval (constL k r) (letterL k r a) x := by
  obtain ⟨e, h₁, h₂⟩ := exists_eval_letterL_sum a lo hi hx hw
  exact ⟨e, _, h₁, h₂⟩

end Counting
