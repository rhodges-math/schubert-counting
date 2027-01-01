module

public import SchubertCounting.Paper.CountingLatticeValue
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Reading the line of substitutions at θ = 0

Along the line `U_i(θ) = I_ℓ + θ(Z_i - I_ℓ)` the entries of `H_ℓ(θ)`, `E_{0,ℓ}(θ)` and `Σ_ℓ` are
Laurent series in `π` whose coefficients are polynomials in `θ` over a field `K`. The leading-data
test describes them over `K(θ)` (`toRatL`); the scalar square is their value at `θ = 0` (`atZeroL`).

* `hahn_coeff_mul_low`, `poly_coeff_mul_low`: a product of two series (or polynomials) vanishing
  below `a` and below `b` vanishes below `a + b`, with coefficient `x_a y_b` at `a + b`.
* `theta_det_read`: if `det H(θ)` has no terms below `D` and `[π^D] det H(θ) = χ_num/χ_den`, then
  the same holds for `det H(0)`, whose coefficient at `D` is `χ(0)`, computed from the lowest
  coefficient of the denominator (cancelling common factors and evaluating at zero).
* `theta_num_read`: the analogous statement for the numerators `N(θ) = E adj(H) Σ` when
  `E H⁻¹ Σ` is integral over `K(θ)` with reduction `C_num/C_den` regular at zero
  (`[π^D] N(0) = χ(0) C(0)`), as in the proof of soundness of the test at one prime.
-/

@[expose] public section

namespace Counting

open Polynomial Matrix

section Low

variable {R : Type*} [CommRing R]

/-- **Products of series vanishing below given orders.** -/
theorem hahn_coeff_mul_low {x y : LaurentSeries R} {a b : ℤ} (hx : ∀ u < a, x.coeff u = 0)
    (hy : ∀ v < b, y.coeff v = 0) :
    (∀ c < a + b, (x * y).coeff c = 0) ∧ (x * y).coeff (a + b) = x.coeff a * y.coeff b := by
  constructor
  · intro c hc
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    obtain ⟨-, -, hs⟩ := Finset.mem_antidiagonal.mp hij
    by_cases h1 : ij.1 < a
    · rw [hx _ h1, zero_mul]
    · rw [hy _ (by omega), mul_zero]
  · rw [HahnSeries.coeff_mul, Finset.sum_eq_single (a, b)]
    · rintro ij hij hne
      obtain ⟨-, -, hs⟩ := Finset.mem_antidiagonal.mp hij
      by_cases h1 : ij.1 < a
      · rw [hx _ h1, zero_mul]
      · by_cases h2 : ij.2 < b
        · rw [hy _ h2, mul_zero]
        · exact absurd (Prod.ext (by omega) (by omega)) hne
    · intro h
      by_contra hne
      exact h (Finset.mem_antidiagonal.mpr ⟨left_ne_zero_of_mul hne,
        right_ne_zero_of_mul hne, rfl⟩)

/-- **Products of polynomials vanishing below given degrees.** -/
theorem poly_coeff_mul_low {f g : R[X]} {a b : ℕ} (hf : ∀ i < a, f.coeff i = 0)
    (hg : ∀ j < b, g.coeff j = 0) :
    (∀ c < a + b, (f * g).coeff c = 0) ∧ (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
  constructor
  · intro c hc
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases h1 : ij.1 < a
    · rw [hf _ h1, zero_mul]
    · rw [hg _ (by omega), mul_zero]
  · rw [coeff_mul, Finset.sum_eq_single (a, b)]
    · rintro ij hij hne
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_cases h1 : ij.1 < a
      · rw [hf _ h1, zero_mul]
      · by_cases h2 : ij.2 < b
        · rw [hg _ h2, mul_zero]
        · exact absurd (Prod.ext (by omega) (by omega)) hne
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (rfl : a + b = a + b)) h

end Low

variable {K : Type*} [Field K]

/-- The Laurent series over `K[θ]` read over `K(θ)`. -/
noncomputable abbrev toRatL : LaurentSeries K[X] →+* LaurentSeries (RatFunc K) :=
  lsMap (algebraMap K[X] (RatFunc K))

/-- The Laurent series over `K[θ]` at `θ = 0`. -/
noncomputable abbrev atZeroL : LaurentSeries K[X] →+* LaurentSeries K :=
  lsMap (Polynomial.evalRingHom 0)

/-- A polynomial `P = n/d` in `K(θ)`: then `n = P d`, so `n` vanishes below the lowest degree `w`
of `d`, and `P(0) d_w = n_w`. -/
theorem eval_zero_of_eq_div {P n d : K[X]} (hd : d ≠ 0)
    (h : algebraMap K[X] (RatFunc K) P = algebraMap _ _ n / algebraMap _ _ d) :
    (∀ i < d.natTrailingDegree, n.coeff i = 0) ∧
      P.coeff 0 * d.coeff d.natTrailingDegree = n.coeff d.natTrailingDegree := by
  have hd' : algebraMap K[X] (RatFunc K) d ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 hd
  have hn : n = P * d := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, h, div_mul_cancel₀ _ hd']
  have hlow := poly_coeff_mul_low (f := P) (g := d) (a := 0) (b := d.natTrailingDegree)
    (fun i hi => absurd hi (Nat.not_lt_zero i))
    (fun j hj => coeff_eq_zero_of_lt_natTrailingDegree hj)
  rw [zero_add] at hlow
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [hn]; exact hlow.1 i hi
  · rw [hn, hlow.2]

variable {ιs ιo ιc : Type*} [Fintype ιs] [DecidableEq ιs]

/-- **The determinant at θ = 0** (`ord det H_ℓ(θ) = ℓ δ` with leading coefficient `χ(θ)`, at
`θ = 0`): if `det H(θ)` has no terms
below `D` over `K(θ)` and `[π^D] det H(θ) = χ_num/χ_den`, then `det H(0)` has no terms below
`D`, and `([π^D] det H(0)) · χ_den,w = χ_num,w` at the lowest degree `w` of `χ_den`. -/
theorem theta_det_read (H : Matrix ιs ιs (LaurentSeries K[X])) {D : ℤ} {χn χd : K[X]}
    (hχd : χd ≠ 0) (hlow : ∀ j < D, ((H.map toRatL).det).coeff j = 0)
    (hD : ((H.map toRatL).det).coeff D = algebraMap _ _ χn / algebraMap _ _ χd) :
    (∀ j < D, ((H.map atZeroL).det).coeff j = 0) ∧
      (∀ i < χd.natTrailingDegree, χn.coeff i = 0) ∧
      ((H.map atZeroL).det).coeff D * χd.coeff χd.natTrailingDegree =
        χn.coeff χd.natTrailingDegree := by
  have eF : (H.map toRatL).det = toRatL H.det := (RingHom.map_det _ H).symm
  have e0 : (H.map atZeroL).det = atZeroL H.det := (RingHom.map_det _ H).symm
  rw [eF] at hlow hD
  rw [e0]
  simp only [lsMap_coeff] at hlow hD ⊢
  obtain ⟨h1, h2⟩ := eval_zero_of_eq_div hχd hD
  refine ⟨fun j hj => ?_, h1, ?_⟩
  · have := hlow j hj
    rw [(map_eq_zero_iff _ (RatFunc.algebraMap_injective K)).1 this, map_zero]
  · rw [coeff_zero_eq_eval_zero] at h2
    simpa using h2

omit [DecidableEq ιs] in
/-- The numerators `E adj(H) Σ` commute with a map of the coefficients. -/
theorem map_obs_adj {T : Type*} [CommRing T] (f : LaurentSeries K[X] →+* T) [DecidableEq ιs]
    (H : Matrix ιs ιs (LaurentSeries K[X])) (O : Matrix ιo ιs (LaurentSeries K[X]))
    (S : Matrix ιs ιc (LaurentSeries K[X])) :
    (O * adjugate H * S).map f = O.map f * adjugate (H.map f) * S.map f := by
  rw [Matrix.map_mul, Matrix.map_mul]
  congr 2
  exact RingHom.map_adjugate f H

/-- **The numerators at θ = 0** (soundness of the test at one prime): with `det H(θ)` as in
`theta_det_read`, `det H(θ) ≠ 0`, and the entry `(u, v)` of `E H(θ)⁻¹ Σ` integral over `K(θ)`
with reduction `c_num/c_den`, `c_num` vanishing below the lowest degree of `c_den` (regular at
zero), the numerator `N(0) = E adj(H(0)) Σ` has no terms below `D` at `(u, v)`, and its
coefficient at `D` is `χ(0) c(0)`. -/
theorem theta_num_read (H : Matrix ιs ιs (LaurentSeries K[X]))
    (O : Matrix ιo ιs (LaurentSeries K[X])) (S : Matrix ιs ιc (LaurentSeries K[X])) {D : ℤ}
    {χn χd cn cd : K[X]} (hχd : χd ≠ 0) (hcd : cd ≠ 0) (hdet : (H.map toRatL).det ≠ 0)
    (hlow : ∀ j < D, ((H.map toRatL).det).coeff j = 0)
    (hD : ((H.map toRatL).det).coeff D = algebraMap _ _ χn / algebraMap _ _ χd) {u : ιo} {v : ιc}
    (hneg : ∀ i < 0, ((O.map toRatL * (H.map toRatL)⁻¹ * S.map toRatL) u v).coeff i = 0)
    (h0 : ((O.map toRatL * (H.map toRatL)⁻¹ * S.map toRatL) u v).coeff 0 =
      algebraMap _ (RatFunc K) cn / algebraMap _ _ cd)
    (hreg : ∀ i < cd.natTrailingDegree, cn.coeff i = 0) :
    (∀ j < D, ((O.map atZeroL * adjugate (H.map atZeroL) * S.map atZeroL) u v).coeff j = 0) ∧
      ((O.map atZeroL * adjugate (H.map atZeroL) * S.map atZeroL) u v).coeff D *
          (χd.coeff χd.natTrailingDegree * cd.coeff cd.natTrailingDegree) =
        χn.coeff χd.natTrailingDegree * cn.coeff cd.natTrailingDegree := by
  have hχn := (theta_det_read H hχd hlow hD).2.1
  have hadjF : adjugate (H.map toRatL) = (H.map toRatL).det • (H.map toRatL)⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hdet, one_smul]
  have hNF : ((O * adjugate H * S).map toRatL) u v =
      (H.map toRatL).det * (O.map toRatL * (H.map toRatL)⁻¹ * S.map toRatL) u v := by
    rw [map_obs_adj, hadjF]
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hl := hahn_coeff_mul_low hlow hneg
  rw [add_zero, ← hNF] at hl
  simp only [Matrix.map_apply, lsMap_coeff] at hl
  rw [← map_obs_adj]
  simp only [Matrix.map_apply, lsMap_coeff, coe_evalRingHom]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [(map_eq_zero_iff _ (RatFunc.algebraMap_injective K)).1 (hl.1 j hj), eval_zero]
  · have hQ : algebraMap K[X] (RatFunc K) (((O * adjugate H * S) u v).coeff D) =
        algebraMap _ _ (χn * cn) / algebraMap _ _ (χd * cd) := by
      rw [hl.2, hD, h0, map_mul, map_mul, div_mul_div_comm]
    obtain ⟨-, h2⟩ := eval_zero_of_eq_div (mul_ne_zero hχd hcd) hQ
    rw [natTrailingDegree_mul hχd hcd,
      (poly_coeff_mul_low (fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi)
        (fun j hj => coeff_eq_zero_of_lt_natTrailingDegree hj)).2,
      (poly_coeff_mul_low hχn hreg).2, coeff_zero_eq_eval_zero] at h2
    exact h2

end Counting
