module

public import SchubertCounting.LinearProgramming.Vectors.Loop
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Tactic.ComputeDegree

/-!
# Long division of polynomials as a loop

Long division of `f` by `g ≠ 0` over a field, with `deg f < N`, runs over the positions
`N - 1, …, 0` (`FPPolynomials.divRun`): at position `j ≥ natDeg g` the multiple
`c X^(j - natDeg g) g`, `c = R_j / lc g`, of `g` is subtracted from the remainder `R`, which
clears its coefficient `j`, and `c X^(j - natDeg g)` is added to the quotient `Q`. Throughout,
`f = Q g + R`; at the end `deg R < deg g`, so `(Q, R) = (f / g, f % g)`
(`FPPolynomials.divRun_eq`).

## Main results

* `FPPolynomials.div_mod_of_eq`: `f = Q g + R` with `deg R < deg g` determines `Q`, `R`.
* `FPPolynomials.divRun_eq`: **long division computes the quotient and the remainder.**
-/

@[expose] public section

namespace FPPolynomials

open Polynomial LinearProgramming

variable {K : Type*} [Field K]

/-- The quotient and the remainder are determined by `f = Q g + R` and `deg R < deg g`. -/
theorem div_mod_of_eq {f g Q R : K[X]} (hg : g ≠ 0) (h : f = Q * g + R)
    (hR : R.degree < g.degree) : f / g = Q ∧ f % g = R := by
  have hdvd : g ∣ f - R := ⟨Q, by rw [h]; ring⟩
  have hmod : f % g = R := by rw [mod_eq_of_dvd_sub hdvd, (mod_eq_self_iff hg).mpr hR]
  refine ⟨?_, hmod⟩
  have h2 := EuclideanDomain.mod_add_div f g
  rw [hmod] at h2
  have h3 : g * (f / g) = g * Q := by linear_combination h2.trans h
  exact mul_left_cancel₀ hg h3

/-- **One step of long division** by `g` at position `j`, on the pair (quotient, remainder). -/
noncomputable def divStep (g : K[X]) (j : ℕ) (s : K[X] × K[X]) : K[X] × K[X] :=
  if g.natDegree ≤ j then
    (s.1 + C (s.2.coeff j * g.leadingCoeff⁻¹) * X ^ (j - g.natDegree),
      s.2 - X ^ (j - g.natDegree) * (C (s.2.coeff j * g.leadingCoeff⁻¹) * g))
  else s

/-- **Long division** of `f` by `g` over the positions `N - 1, …, 0`, from `(0, f)`. -/
noncomputable def divRun (N : ℕ) (f g : K[X]) : K[X] × K[X] :=
  loopN (fun k s => divStep g (N - 1 - k) s) N (0, f)

/-- The invariant of long division: `f = Q g + R`, and after `k` steps the coefficients of `R`
at the positions `≥ N - k` and `≥ natDeg g` vanish. -/
theorem divRun_inv {N : ℕ} {f g : K[X]} (hg : g ≠ 0) (hf : f.degree < N) :
    ∀ k ≤ N, f = (loopN (fun k s => divStep g (N - 1 - k) s) k (0, f)).1 * g +
      (loopN (fun k s => divStep g (N - 1 - k) s) k (0, f)).2 ∧
      ∀ i, N - k ≤ i → g.natDegree ≤ i →
        (loopN (fun k s => divStep g (N - 1 - k) s) k (0, f)).2.coeff i = 0
  | 0, _ => ⟨by simp, fun i hi _ => (degree_lt_iff_coeff_zero f N).mp hf i (by omega)⟩
  | k + 1, hk => by
    obtain ⟨h1, h2⟩ := divRun_inv hg hf k (by omega)
    rw [loopN_succ]
    set s := loopN (fun k s => divStep g (N - 1 - k) s) k (0, f)
    unfold divStep
    split_ifs with hd
    · refine ⟨by dsimp only; linear_combination h1, fun i hi hdi => ?_⟩
      dsimp only
      have hj : N - 1 - k ≤ i := by omega
      rw [coeff_sub, coeff_X_pow_mul', ite_eq_left (by omega), coeff_C_mul]
      rcases Nat.eq_or_lt_of_le hj with hij | hij
      · subst hij
        rw [show N - 1 - k - (N - 1 - k - g.natDegree) = g.natDegree by omega, coeff_natDegree,
          mul_assoc, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg), mul_one, sub_self]
      · rw [h2 i (by omega) hdi, coeff_eq_zero_of_natDegree_lt (p := g) (by omega), mul_zero,
          sub_zero]
    · exact ⟨h1, fun i hi hdi => h2 i (by omega) hdi⟩

/-- **Long division computes the quotient and the remainder**, for `g ≠ 0` and `deg f < N`. -/
theorem divRun_eq {N : ℕ} {f g : K[X]} (hg : g ≠ 0) (hf : f.degree < N) :
    divRun N f g = (f / g, f % g) := by
  obtain ⟨h1, h2⟩ := divRun_inv hg hf N le_rfl
  have hR : (divRun N f g).2.degree < g.degree := by
    rw [degree_eq_natDegree hg, degree_lt_iff_coeff_zero]
    exact fun i hi => h2 i (by omega) hi
  obtain ⟨hq, hr⟩ := div_mod_of_eq hg h1 hR
  exact Prod.ext hq.symm hr.symm

end FPPolynomials
