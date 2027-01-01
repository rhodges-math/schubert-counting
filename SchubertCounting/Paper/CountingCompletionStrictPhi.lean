module

public import SchubertCounting.Paper.CountingCompletionStrictOre
public import SchubertCounting.Paper.CountingCompletionStrictTwist

/-!
# `φ_a(f) = π^d f` for homogeneous `f`

Let `f ∈ 𝔻` have every word of its Magnus expansion of primary value `d`. For a central
indeterminate `λ`, the termwise rescaling `U_i ↦ λ^{a_i} U_i` of the group series field over
`𝕜(λ)` (here over `𝕜((λ))`, `wtTwist`) sends `f` to `λ^d f`. The division ring `𝔻(λ)`
(`CentralFrac`) embeds in this field (`fracSeries`), since a nonzero polynomial `∑ u_i λ^i`
has, at a group element in the support of some `u_i`, a nonzero scalar polynomial as
coefficient. Hence `f((λ^{a_i} U_i)_i) = λ^d f` in `𝔻(λ)` (`eval_reflect`), and mapping `λ` to `π`
in `𝔻((π))` (`fracLaur`) gives `φ_a(f) = π^d f` (`eval_letterL_homog`). Summing the finitely
many coefficients of a Laurent polynomial with homogeneous coefficients of the right weights
gives a preimage under `φ_a` (`exists_eval_letterL`).
-/

@[expose] public section

namespace Counting

open SkewFields Polynomial

section Reflect

variable {k ι S T : Type*} [Field k] [DivisionRing S] [DivisionRing T]

omit [Field k] in
/-- Values in a division ring `T` of an expression at the images of constants and letters of a
division ring `S ⊆ T` come from values in `S`. -/
theorem eval_reflect (φ : S →+* T) {c : k → S} {X : ι → S} {e : RatExpr k ι} {y : T}
    (h : e.Eval (fun q => φ (c q)) (fun i => φ (X i)) y) : ∃ x, e.Eval c X x ∧ φ x = y := by
  induction e generalizing y with
  | const q => cases h; exact ⟨c q, .const q, rfl⟩
  | letter i => cases h; exact ⟨X i, .letter i, rfl⟩
  | add e f ihe ihf =>
    cases h with
    | add he hf =>
      obtain ⟨x, hx, rfl⟩ := ihe he
      obtain ⟨x', hx', rfl⟩ := ihf hf
      exact ⟨x + x', .add hx hx', map_add φ x x'⟩
  | mul e f ihe ihf =>
    cases h with
    | mul he hf =>
      obtain ⟨x, hx, rfl⟩ := ihe he
      obtain ⟨x', hx', rfl⟩ := ihf hf
      exact ⟨x * x', .mul hx hx', map_mul φ x x'⟩
  | inv e ih =>
    cases h with
    | inv he h1 h2 =>
      obtain ⟨x, hx, rfl⟩ := ih he
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [map_zero, mul_zero] at h2
        exact zero_ne_one h2
      refine ⟨x⁻¹, .inv hx (mul_inv_cancel₀ hx0) (inv_mul_cancel₀ hx0), ?_⟩
      rw [map_inv₀]
      exact (eq_inv_of_mul_eq_one_right h1).symm

end Reflect

variable {k : Type} [Field k] {r : ℕ}

section Powers

variable {D : Type*} [DivisionRing D]

/-- `π^n = (π^1)^n`. -/
theorem piPow_one_pow (n : ℕ) : (piPow 1 : Laur D) ^ n = piPow n := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, piPow_zero]
  | succ n ih => rw [pow_succ, ih, piPow_mul, Nat.cast_succ]

/-- `π^n = (π^1)^n` for `n ∈ ℤ`. -/
theorem piPow_one_zpow (n : ℤ) : (piPow 1 : Laur D) ^ n = piPow n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, piPow_one_pow]
  · rw [zpow_neg, zpow_natCast, piPow_one_pow]
    exact (eq_inv_of_mul_eq_one_right (by rw [piPow_mul, add_neg_cancel, piPow_zero])).symm

end Powers

/-- The central indeterminate `λ` of `𝕜((λ))`. -/
noncomputable def lamL : (Laurent k)ˣ :=
  Units.mk0 (MNSeries.of (Multiplicative.ofAdd (1 : ℤ)))
    (fun h => by
      have := congrArg (fun x : Laurent k => x.coeff (Multiplicative.ofAdd (1 : ℤ))) h
      simp only [MNSeries.of_apply, MNSeries.coeff_single_same, MNSeries.coeff_zero] at this
      exact one_ne_zero this)

/-- `λ` as an element of `𝕜((λ))`. -/
noncomputable abbrev lamV : Laurent k := (lamL : (Laurent k)ˣ)

/-- The powers of `λ` in `𝕜((λ))`. -/
theorem lamL_zpow (n : ℤ) : ((lamL ^ n : (Laurent k)ˣ) : Laurent k) =
    MNSeries.of (Multiplicative.ofAdd n) := by
  rw [Units.val_zpow_eq_zpow_val]
  exact piPow_one_zpow (D := k) n

/-- The coefficientwise inclusion `𝔻 → 𝕜((λ))((F))`. -/
noncomputable def skewToSer : SkewD k r →+* SeriesField (Laurent k) (Fin r) 0 :=
  (extendConst (K := Laurent k) 0).comp (rationalClosure k (Fin r) 0).subtype

/-- `𝔻[λ] → 𝕜((λ))((F))`, `λ` a central constant. -/
noncomputable def polySeries : (SkewD k r)[X] →+* SeriesField (Laurent k) (Fin r) 0 :=
  eval₂RingHom' skewToSer (algebraMap (Laurent k) _ (lamV (k := k)))
    fun _ => (Algebra.commute_algebraMap_left _ _).symm

/-- The natural powers of `λ` in `𝕜((λ))`. -/
theorem lamL_pow (n : ℕ) :
    (lamV (k := k)) ^ n = MNSeries.of (Multiplicative.ofAdd (n : ℤ)) := by
  have := lamL_zpow (k := k) n
  rwa [zpow_natCast, Units.val_pow_eq_pow_val] at this

/-- The coefficient of `[g] λ^m` in the image of `∑ u_i λ^i` is the coefficient of `[g]` in
`u_m`. -/
theorem coeff_polySeries (p : (SkewD k r)[X]) (g : CostGroup (Fin r) 0) (m : ℕ) :
    ((polySeries p).coeff g).coeff (Multiplicative.ofAdd (m : ℤ)) =
      ((p.coeff m : SkewD k r) : SeriesField k (Fin r) 0).coeff g := by
  have hsum : ∀ (s : Finset ℕ) (F : ℕ → SeriesField (Laurent k) (Fin r) 0),
      ((∑ i ∈ s, F i).coeff g).coeff (Multiplicative.ofAdd (m : ℤ)) =
        ∑ i ∈ s, ((F i).coeff g).coeff (Multiplicative.ofAdd (m : ℤ)) := by
    intro s F
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, MNSeries.coeff_add, MNSeries.coeff_add, ih]
  have hterm : ∀ i : ℕ, ((skewToSer (p.coeff i) *
      algebraMap (Laurent k) (SeriesField (Laurent k) (Fin r) 0) (lamV (k := k)) ^ i).coeff
        g).coeff (Multiplicative.ofAdd (m : ℤ)) =
      if m = i then ((p.coeff i : SkewD k r) : SeriesField k (Fin r) 0).coeff g else 0 := by
    intro i
    rw [← map_pow, MNSeries.algebraMap_apply, MNSeries.coeff_mul_single, inv_one, mul_one,
      lamL_pow]
    change (algebraMap k (Laurent k) (((p.coeff i : SkewD k r) : SeriesField k (Fin r) 0).coeff
      g) * MNSeries.of (Multiplicative.ofAdd (i : ℤ))).coeff (Multiplicative.ofAdd (m : ℤ)) = _
    rw [MNSeries.algebraMap_apply, MNSeries.coeff_single_mul, inv_one, one_mul,
      MNSeries.of_apply, MNSeries.coeff_single]
    by_cases h : m = i
    · subst h; simp
    · have h2 : Multiplicative.ofAdd (m : ℤ) ≠ Multiplicative.ofAdd (i : ℤ) :=
        fun h' => h (by exact_mod_cast Multiplicative.ofAdd.injective h')
      simp only [h2, h, ↓reduceIte, mul_zero]
  rw [polySeries, eval₂RingHom'_apply, eval₂_eq_sum_range, hsum]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl

/-- `𝔻[λ] → 𝕜((λ))((F))` is injective. -/
theorem polySeries_injective : Function.Injective (polySeries (k := k) (r := r)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext m
  rw [Polynomial.coeff_zero]
  have h : ∀ g, ((p.coeff m : SkewD k r) : SeriesField k (Fin r) 0).coeff g = 0 := fun g => by
    rw [← coeff_polySeries p g m, hp]
    rfl
  rw [h]
  rfl

/-- `𝔻[λ] → 𝔻((π))`, `λ ↦ π`. -/
noncomputable def polyLaur : (SkewD k r)[X] →+* Laur (SkewD k r) :=
  eval₂RingHom' MNSeries.C (piPow 1) fun u =>
    (show Commute (piPow 1) (MNSeries.C u) from piPow_comm 1 _).symm

/-- The coefficient of `π^m` in the image of `∑ u_i λ^i` is `u_m`. -/
theorem coeffL_polyLaur (p : (SkewD k r)[X]) (m : ℕ) : coeffL (polyLaur p) m = p.coeff m := by
  rw [polyLaur, eval₂RingHom'_apply, eval₂_eq_sum_range, coeffL_sum]
  simp only [piPow_one_pow, coeffL_C_mul, coeffL_piPow, Nat.cast_inj, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]

/-- `𝔻[λ] → 𝔻((π))` is injective. -/
theorem polyLaur_injective : Function.Injective (polyLaur (k := k) (r := r)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext m
  rw [← coeffL_polyLaur, hp, Polynomial.coeff_zero]
  rfl

/-- `𝔻(λ) → 𝕜((λ))((F))`. -/
noncomputable def fracSeries : CentralFrac (SkewD k r) →+* SeriesField (Laurent k) (Fin r) 0 :=
  fracLift polySeries polySeries_injective

/-- `𝔻(λ) → 𝔻((π))`, `λ ↦ π`. -/
noncomputable def fracLaur : CentralFrac (SkewD k r) →+* Laur (SkewD k r) :=
  fracLift polyLaur polyLaur_injective

end Counting
