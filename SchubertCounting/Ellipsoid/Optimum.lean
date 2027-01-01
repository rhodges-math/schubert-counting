module

public import SchubertCounting.Ellipsoid.RunFinal
public import SchubertCounting.Ellipsoid.Lex
public import SchubertCounting.Ellipsoid.Recover

/-!
# The exact optimum from a run of the ellipsoid method

This assembles the mathematics of strong optimization from strong separation for a bounded
full-dimensional rational polyhedron `P = {x | C x ≤ b}` (Grötschel, Lovász and Schrijver,
*Geometric Algorithms and Combinatorial Optimization*, Theorem 6.4.9, for bounded
full-dimensional polyhedra in dimension at least two). Let `H ≥ (d m U²)^d` and
`c' = lexObj H c` for an integer objective `c`.

* `c'` has a unique optimal vertex `v`, and `v` maximizes `c` on `P`
  (`Ellipsoid.exists_unique_lex_max`).
* Every point `x ∈ P` with `c'·x ≥ c'·v − η`, `η = 1/(8H⁵)`, is within `1/(4H²)` of `v`
  (`Ellipsoid.norm_sub_le_gap`), so the coordinates of `v` are the convergents of those of `x`
  with denominator at most `H` that are closest to them (`Ellipsoid.recover`).
* A run of the sliding-objective method for `c'` that is long enough has such a centre
  (`Ellipsoid.run_finds`).

## Main results

* `Ellipsoid.exact_optimum`.
-/

@[expose] public section

namespace Ellipsoid

open Matrix

variable {d m : ℕ}

/-- The accuracy `1/(8H⁵)` at which a nearly optimal point rounds to the optimal vertex. -/
noncomputable def roundAcc (H : ℕ) : ℝ := 1 / (8 * (H : ℝ) ^ 5)

/-- **Exact optimum.** For a bounded rational polyhedron with nonempty interior in dimension
`d ≥ 2`, a bound `H ≥ (d m U²)^d` and an integer objective `c`, there is a vertex `v` maximizing
`c` such that

* every long enough run of the sliding-objective method for `c' = lexObj H c` has a centre in
  `P` with `c'`-value at least `c'·v − η`, `η = 1/(8H⁵)`; and
* every point `x ∈ P` with `c'·x ≥ c'·v − η` determines `v`: each `vⱼ` is a convergent of `xⱼ`,
  and the only convergent of `xⱼ` with denominator at most `H` that is at least as close. -/
theorem exact_optimum (hd : 2 ≤ d) {C : Fin m → Fin d → ℤ} {b : Fin m → ℤ} {U : ℕ}
    (hC : ∀ i j, |C i j| ≤ U) (hb : ∀ i, |b i| ≤ U) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ x ∈ polyhedron C b, ∀ j, |x j| ≤ R) (hint : (interior (polyhedron C b)).Nonempty)
    {H : ℕ} (hH : vertexBound d m U ≤ H) (c : Fin d → ℤ) :
    ∃ v ∈ (polyhedron C b).extremePoints ℝ, (∀ x ∈ polyhedron C b, cvec c ⬝ᵥ x ≤ cvec c ⬝ᵥ v) ∧
      (∀ {μ ε δ : ℝ} {K : ℕ}, 1 ≤ μ → 0 ≤ ε → 0 ≤ δ →
        (1 + δ) ^ 2 ≤ μ - d * ε / (lamRatio d * (lamRatio d ^ K * (d * R ^ 2))) →
        ∀ (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (a : ℕ → Fin d → ℝ),
        A 0 = ((d : ℝ) * R ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) → a 0 = 0 →
        (∀ k < K, RunStep (polyhedron C b) (cvec (lexObj H c)) μ ε δ
          (lamRatio d ^ k * (d * R ^ 2)) (A k) (a k) (A (k + 1)) (a (k + 1))) →
        (4 * d) ^ d * (runFactor d K μ ε (d * R ^ 2) ^ K * ((d : ℝ) * R ^ 2) ^ d) <
          (roundAcc H / (roundAcc H +
            2 * H * ∑ i, |(lexObj H c i : ℝ)|)) ^ (2 * d) /
            (H : ℝ) ^ (4 * d) →
        ∃ k < K, a k ∈ polyhedron C b ∧
          cvec (lexObj H c) ⬝ᵥ v - roundAcc H ≤
            cvec (lexObj H c) ⬝ᵥ a k) ∧
      ∀ x ∈ polyhedron C b,
        cvec (lexObj H c) ⬝ᵥ v - roundAcc H ≤
          cvec (lexObj H c) ⬝ᵥ x →
        ∃ q : Fin d → ℚ, (∀ j, v j = q j) ∧ ∀ j, (∃ n, (x j).convergent n = q j) ∧
          ∀ n, ((x j).convergent n).den ≤ H →
            |x j - (x j).convergent n| ≤ |x j - q j| → (x j).convergent n = q j := by
  set c' := lexObj H c
  have hbdd : ∃ R' : ℝ, ∀ x ∈ polyhedron C b, ∀ j, |x j| ≤ R' := ⟨R, hR⟩
  have hne : (polyhedron C b).Nonempty := hint.mono interior_subset
  obtain ⟨v, hv, huniq, hopt⟩ := exists_unique_lex_max hC hb hbdd hne hH c
  have hsv := (isSmall_of_extreme hC hb hv).mono hH
  have hH1 : (1 : ℝ) ≤ H := by
    obtain ⟨D, hD0, hDH, -⟩ := hsv
    have : (1 : ℤ) ≤ (H : ℤ) := by omega
    exact_mod_cast this
  have hη : 0 < roundAcc H := by unfold roundAcc; positivity
  refine ⟨v, hv, hopt, fun hμ hε hδ hround A a hA₀ ha₀ hstep hK =>
    run_finds hd hC hb hR0 hR hint hH hv hη hμ hε hδ hround A a hA₀ ha₀ hstep hK, ?_⟩
  intro x hx hval
  apply recover hsv
  have hsharp := norm_sub_le_gap hC hb hbdd hH hv huniq hx
  calc ‖x - v‖ ≤ 2 * (H : ℝ) ^ 3 * (cvec c' ⬝ᵥ v - cvec c' ⬝ᵥ x) := hsharp
    _ ≤ 2 * (H : ℝ) ^ 3 * roundAcc H :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1 / (4 * (H : ℝ) ^ 2) := by unfold roundAcc; field_simp; ring
    _ < 1 / (2 * (H : ℝ) ^ 2) := by
        apply one_div_lt_one_div_of_lt (by positivity); nlinarith

end Ellipsoid
