import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Weighted Laurent images of polynomials (for the weight-change bounds)

For weights `w : σ → ℤ` on the variables, a polynomial `P ∈ 𝕜[σ]` and an injective ring
homomorphism `ι : 𝕜[σ] → L` into a field, `wtMap ι w P ∈ L((π))` substitutes `π^{w_s} ι(X_s)`
for each variable `X_s`. In the proof of the weight-change bounds this is the effect of the costs on
an evaluation at generic matrices: the letter `U_i` at cost `a_i` becomes `π^{a_i} X_i`.

* `wtMap_monomial`: a monomial `c X^m` goes to `π^{w·m} ι(c X^m)`;
* `exists_order_wtMap`: for `P ≠ 0`, the order of `wtMap ι w P` is the least weight `w·m` over
  the monomials `m` of `P` (distinct groups cannot cancel); in particular `wtMap ι w P ≠ 0`;
* `abs_order_wtMap_sub_le`: if every monomial `m` of `P` satisfies `|w'·m - c (w·m)| ≤ B` with
  `c ≥ 0`, then `|ord wtMap ι w' P - c ord wtMap ι w P| ≤ B` (for every `α` the difference from
  `m` times the old weight has absolute value at most `ℓ r`, so the same holds for the minima);
* `wtLift`: the extension of `wtMap` to the fraction field.
-/

namespace Counting

namespace CostChange

open MvPolynomial Finset

variable {σ k L : Type*} [Field k] [Field L]

/-- The weight `w·m = ∑_s m_s w_s` of the monomial `X^m`. -/
def monoWt (w : σ → ℤ) (m : σ →₀ ℕ) : ℤ := m.sum fun s n => (n : ℤ) * w s

/-- The weighted Laurent image: `X_s ↦ π^{w_s} ι(X_s)` and constants `c ↦ ι(c)`. -/
noncomputable def wtMap (ι : MvPolynomial σ k →+* L) (w : σ → ℤ) :
    MvPolynomial σ k →+* LaurentSeries L :=
  eval₂Hom ((HahnSeries.C).comp (ι.comp MvPolynomial.C))
    fun s => HahnSeries.single (w s) (ι (X s))

/-- A finite product of monomials in `π`. -/
theorem prod_single_laurent {α : Type*} (S : Finset α) (e : α → ℤ) (x : α → L) :
    ∏ s ∈ S, (HahnSeries.single (e s) (x s) : LaurentSeries L) =
      HahnSeries.single (∑ s ∈ S, e s) (∏ s ∈ S, x s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha, ih, HahnSeries.single_mul_single]

/-- A monomial `c X^m` goes to `π^{w·m} ι(c X^m)`. -/
theorem wtMap_monomial (ι : MvPolynomial σ k →+* L) (w : σ → ℤ) (m : σ →₀ ℕ) (c : k) :
    wtMap ι w (monomial m c) = HahnSeries.single (monoWt w m) (ι (monomial m c)) := by
  classical
  rw [wtMap, coe_eval₂Hom, eval₂_monomial, monomial_eq, map_mul, Finsupp.prod, Finsupp.prod,
    map_prod]
  simp_rw [HahnSeries.single_pow, map_pow]
  rw [prod_single_laurent, RingHom.comp_apply, RingHom.comp_apply, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, monoWt, Finsupp.sum]
  congr 1

/-- The coefficient of `π^e` in `wtMap ι w P` is the image of the part of `P` of weight `e`. -/
theorem coeff_wtMap (ι : MvPolynomial σ k →+* L) (w : σ → ℤ) (P : MvPolynomial σ k) (e : ℤ) :
    (wtMap ι w P).coeff e =
      ι (∑ m ∈ P.support.filter (fun m => monoWt w m = e), monomial m (P.coeff m)) := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, HahnSeries.coeff_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [wtMap_monomial, HahnSeries.coeff_single]
  by_cases h : monoWt w m = e
  · simp [h]
  · simp [h, Ne.symm h]

/-- The part of weight `e` of a polynomial is nonzero if some monomial has weight `e`. -/
theorem filter_sum_ne_zero (w : σ → ℤ) {P : MvPolynomial σ k} {m₀ : σ →₀ ℕ}
    (hm : m₀ ∈ P.support) :
    (∑ m ∈ P.support.filter (fun m => monoWt w m = monoWt w m₀), monomial m (P.coeff m)) ≠ 0 := by
  classical
  intro h
  have hmem : m₀ ∈ P.support.filter (fun m => monoWt w m = monoWt w m₀) :=
    mem_filter.mpr ⟨hm, rfl⟩
  have : (∑ m ∈ P.support.filter (fun m => monoWt w m = monoWt w m₀),
      monomial m (P.coeff m)).coeff m₀ = 0 := by rw [h]; simp
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem m₀ hmem (fun b _ hb => by
    simp [coeff_monomial, hb]), coeff_monomial, ite_eq_left (rfl : m₀ = m₀)] at this
  exact (mem_support_iff.mp hm) this

/-- **No cancellation between weights**: for `P ≠ 0` the order of `wtMap ι w P` is the least
weight of a monomial of `P`. -/
theorem exists_order_wtMap {ι : MvPolynomial σ k →+* L} (hι : Function.Injective ι)
    (w : σ → ℤ) {P : MvPolynomial σ k} (hP : P ≠ 0) :
    wtMap ι w P ≠ 0 ∧ ∃ m₀ ∈ P.support, (wtMap ι w P).order = monoWt w m₀ ∧
      ∀ m ∈ P.support, monoWt w m₀ ≤ monoWt w m := by
  classical
  obtain ⟨m₀, hm₀, hmin⟩ := P.support.exists_min_image (monoWt w)
    (support_nonempty.mpr hP)
  have hc : (wtMap ι w P).coeff (monoWt w m₀) ≠ 0 := by
    rw [coeff_wtMap]
    exact fun h => filter_sum_ne_zero w hm₀ (hι (h.trans (map_zero ι).symm))
  have hne : wtMap ι w P ≠ 0 := fun h => hc (by rw [h, HahnSeries.coeff_zero])
  refine ⟨hne, m₀, hm₀, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ?_, hmin⟩
  by_contra hlt
  rw [not_le] at hlt
  have h0 : (wtMap ι w P).coeff (wtMap ι w P).order = 0 := by
    rw [coeff_wtMap, Finset.filter_false_of_mem (fun m hm h => absurd (hmin m hm)
      (by rw [h]; exact not_le.mpr hlt)), Finset.sum_empty, map_zero]
  exact hne (HahnSeries.coeff_order_eq_zero.mp h0)

/-- `wtMap ι w` is injective when `ι` is. -/
theorem wtMap_injective {ι : MvPolynomial σ k →+* L} (hι : Function.Injective ι) (w : σ → ℤ) :
    Function.Injective (wtMap ι w) :=
  (injective_iff_map_eq_zero _).mpr fun P hP => by
    by_contra h
    exact (exists_order_wtMap hι w h).1 hP

/-- Minima of two functions on a finite set that are close pointwise are close. -/
theorem abs_min_sub_le {α : Type*} {S : Finset α} {f g : α → ℤ} {c B : ℤ} (hc : 0 ≤ c)
    (h : ∀ x ∈ S, |g x - c * f x| ≤ B) {x₀ y₀ : α} (hx₀ : x₀ ∈ S)
    (hfx : ∀ x ∈ S, f x₀ ≤ f x) (hy₀ : y₀ ∈ S) (hgy : ∀ x ∈ S, g y₀ ≤ g x) :
    |g y₀ - c * f x₀| ≤ B := by
  have h1 := abs_le.mp (h x₀ hx₀)
  have h2 := abs_le.mp (h y₀ hy₀)
  have h3 := hgy x₀ hx₀
  have h4 : c * f x₀ ≤ c * f y₀ := mul_le_mul_of_nonneg_left (hfx y₀ hy₀) hc
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The orders at two weights.** If every monomial `m` of `P ≠ 0` satisfies
`|w'·m - c (w·m)| ≤ B` with `c ≥ 0`, then the orders satisfy the same bound. -/
theorem abs_order_wtMap_sub_le {ι : MvPolynomial σ k →+* L} (hι : Function.Injective ι)
    {w w' : σ → ℤ} {P : MvPolynomial σ k} (hP : P ≠ 0) {c B : ℤ} (hc : 0 ≤ c)
    (h : ∀ m ∈ P.support, |monoWt w' m - c * monoWt w m| ≤ B) :
    |(wtMap ι w' P).order - c * (wtMap ι w P).order| ≤ B := by
  obtain ⟨-, m₀, hm₀, ho, hmin⟩ := exists_order_wtMap hι w hP
  obtain ⟨-, m₁, hm₁, ho', hmin'⟩ := exists_order_wtMap hι w' hP
  rw [ho, ho']
  exact abs_min_sub_le hc h hm₀ hmin hm₁ hmin'

variable (σ k) in
/-- The extension of `wtMap` to the field of rational functions `𝕜(σ)`. -/
noncomputable def wtLift (w : σ → ℤ) :
    FractionRing (MvPolynomial σ k) →+* LaurentSeries (FractionRing (MvPolynomial σ k)) :=
  IsFractionRing.lift (wtMap_injective (IsFractionRing.injective (MvPolynomial σ k)
    (FractionRing (MvPolynomial σ k))) w)

/-- `wtLift` extends `wtMap`. -/
theorem wtLift_algebraMap (w : σ → ℤ) (P : MvPolynomial σ k) :
    wtLift σ k w (algebraMap _ _ P) = wtMap (algebraMap _ _) w P :=
  IsFractionRing.lift_algebraMap _ _

end CostChange

end Counting
