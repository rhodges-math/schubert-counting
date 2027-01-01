module

public import SchubertCounting.Ellipsoid.Vertices

/-!
# Making the optimal vertex unique

Let `c` be an integer objective on a bounded rational polyhedron whose vertices are small with
bound `H` (`Ellipsoid.IsSmall`). With `T = 2H² + 1`, the perturbed objective
`c'ⱼ = T^d cⱼ + T^j` (`Ellipsoid.lexObj`) separates any two distinct vertices, and it respects
the order of `c` between vertices of different `c`-value (`Ellipsoid.lexObj_lt`). Hence `c'` has a
unique maximizing vertex, and that vertex maximizes `c` on the whole polyhedron
(`Ellipsoid.exists_unique_lex_max`). This is the device of the base-`(N+1)` digits in the proof of
Proposition 12.4, used here to make the exact optimum computable by rounding.

The arithmetic fact behind it: integers `βⱼ` with `|βⱼ| ≤ B < T` have
`|Σ_{j<k} T^j βⱼ| < T^k`, and the sum vanishes only if all `βⱼ` do
(`Ellipsoid.abs_digits_lt`, `Ellipsoid.digits_eq_zero`).

## Main definitions

* `Ellipsoid.lexObj H c`: the perturbed objective.

## Main results

* `Ellipsoid.exists_unique_lex_max`: the unique optimal vertex of `c'`, optimal for `c`.
-/

@[expose] public section

namespace Ellipsoid

open Matrix

variable {d m : ℕ}

/-- The sum `Σ_{j<k} T^j βⱼ` of integer digits. -/
def digits (T : ℤ) : (k : ℕ) → (Fin k → ℤ) → ℤ
  | 0, _ => 0
  | k + 1, β => β 0 + T * digits T k (fun j => β j.succ)

/-- An integer combination with small digits is its base-`T` value. -/
theorem digits_eq_sum (T : ℤ) : ∀ (k : ℕ) (β : Fin k → ℤ),
    digits T k β = ∑ j : Fin k, T ^ (j : ℕ) * β j
  | 0, _ => by simp [digits]
  | k + 1, β => by
    rw [digits, digits_eq_sum T k, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Digits at most `B < T` in absolute value give a sum below `T^k`. -/
theorem abs_digits_lt {T B : ℤ} (hB : 0 ≤ B) (hT : B < T) : ∀ (k : ℕ) (β : Fin k → ℤ),
    (∀ j, |β j| ≤ B) → |digits T k β| ≤ T ^ k - 1
  | 0, _, _ => by simp [digits]
  | k + 1, β, hβ => by
    have ih := abs_digits_lt hB hT k (fun j => β j.succ) (fun j => hβ j.succ)
    rw [digits]
    have h0 := hβ 0
    have hT0 : 0 < T := lt_of_le_of_lt hB hT
    calc |β 0 + T * digits T k fun j => β j.succ|
        ≤ |β 0| + T * |digits T k fun j => β j.succ| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_pos hT0]
      _ ≤ (T - 1) + T * (T ^ k - 1) := by
          have := mul_le_mul_of_nonneg_left ih hT0.le
          linarith
      _ = T ^ (k + 1) - 1 := by ring

/-- Digits at most `B < T` in absolute value with vanishing sum all vanish. -/
theorem digits_eq_zero {T B : ℤ} (hB : 0 ≤ B) (hT : B < T) : ∀ (k : ℕ) (β : Fin k → ℤ),
    (∀ j, |β j| ≤ B) → digits T k β = 0 → ∀ j, β j = 0
  | 0, _, _, _ => fun j => j.elim0
  | k + 1, β, hβ, h => by
    rw [digits] at h
    have hT0 : 0 < T := lt_of_le_of_lt hB hT
    have h0 : β 0 = 0 := by
      have hdvd : T ∣ β 0 := ⟨-digits T k fun j => β j.succ, by linarith⟩
      have := hβ 0
      by_contra hne
      have := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdvd)
      linarith
    have hrest : digits T k (fun j => β j.succ) = 0 := by
      rw [h0, zero_add] at h
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hT0.ne'
      · exact h
    have ih := digits_eq_zero hB hT k _ (fun j => hβ j.succ) hrest
    intro j
    refine Fin.cases h0 (fun j => ih j) j

/-- The lexicographically perturbed objective `c'ⱼ = T^d cⱼ + T^j` with `T = 2H² + 1`. -/
def lexObj (H : ℕ) (c : Fin d → ℤ) : Fin d → ℤ :=
  fun j => (2 * (H : ℤ) ^ 2 + 1) ^ d * c j + (2 * (H : ℤ) ^ 2 + 1) ^ (j : ℕ)

/-- The scaled difference of the perturbed values of two small points: with denominators `D`,
`D'`, `D D' (c'·v − c'·w) = T^d α + Σ T^j βⱼ` for integers `α = D D' (c·v − c·w)` and
`βⱼ = D D' (vⱼ − wⱼ)` with `|βⱼ| ≤ 2H²`. -/
theorem lexObj_diff {H : ℕ} {v w : Fin d → ℝ} (hv : IsSmall H v) (hw : IsSmall H w)
    (c : Fin d → ℤ) :
    ∃ Δ : ℤ, 0 < Δ ∧ ∃ α : ℤ, ∃ β : Fin d → ℤ, (∀ j, |β j| ≤ 2 * (H : ℤ) ^ 2) ∧
      (Δ : ℝ) * (cvec c ⬝ᵥ v - cvec c ⬝ᵥ w) = α ∧ (∀ j, (Δ : ℝ) * (v j - w j) = β j) ∧
      (Δ : ℝ) * (cvec (lexObj H c) ⬝ᵥ v - cvec (lexObj H c) ⬝ᵥ w) =
        ((2 * (H : ℤ) ^ 2 + 1) ^ d * α + digits (2 * (H : ℤ) ^ 2 + 1) d β : ℤ) := by
  obtain ⟨D, hD, hDH, N, hN, hvN⟩ := hv
  obtain ⟨D', hD', hDH', N', hN', hwN⟩ := hw
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hDr' : (D' : ℝ) ≠ 0 := by exact_mod_cast hD'.ne'
  set β : Fin d → ℤ := fun j => D' * N j - D * N' j
  have hβ : ∀ j, (D * D' : ℤ) * (v j - w j) = β j := fun j => by
    rw [hvN j, hwN j]; simp only [β]; push_cast; field_simp
  refine ⟨D * D', mul_pos hD hD', ∑ j, c j * β j, β, fun j => ?_, ?_, fun j => ?_, ?_⟩
  · simp only [β]
    calc |D' * N j - D * N' j| ≤ |D' * N j| + |D * N' j| := abs_sub _ _
      _ = |D'| * |N j| + |D| * |N' j| := by rw [abs_mul, abs_mul]
      _ ≤ H * H + H * H := by
          rw [abs_of_pos hD, abs_of_pos hD']
          gcongr
          · exact hN j
          · exact hN' j
      _ = 2 * (H : ℤ) ^ 2 := by ring
  · simp only [dotProduct, cvec, ← Finset.sum_sub_distrib, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hβ j]; push_cast; ring
  · exact_mod_cast hβ j
  · rw [digits_eq_sum]
    simp only [dotProduct, cvec, lexObj, ← Finset.sum_sub_distrib, Finset.mul_sum]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hβ j
    push_cast at this
    rw [← this]; ring

/-- The perturbed objective respects strict comparisons of the original one between small
points. -/
theorem lexObj_lt {H : ℕ} {v w : Fin d → ℝ} (hv : IsSmall H v) (hw : IsSmall H w)
    {c : Fin d → ℤ} (h : cvec c ⬝ᵥ w < cvec c ⬝ᵥ v) :
    cvec (lexObj H c) ⬝ᵥ w < cvec (lexObj H c) ⬝ᵥ v := by
  obtain ⟨Δ, hΔ, α, β, hβ, hα, -, hX⟩ := lexObj_diff hv hw c
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hα1 : 1 ≤ α := by
    have : (0 : ℝ) < α := by rw [← hα]; exact mul_pos hΔr (by linarith)
    exact_mod_cast this
  have hdig := abs_digits_lt (T := 2 * (H : ℤ) ^ 2 + 1) (by positivity) (by linarith) d β hβ
  have hTd : 0 < (2 * (H : ℤ) ^ 2 + 1) ^ d := by positivity
  have hpos : 0 < (2 * (H : ℤ) ^ 2 + 1) ^ d * α + digits (2 * (H : ℤ) ^ 2 + 1) d β := by
    have := neg_abs_le (digits (2 * (H : ℤ) ^ 2 + 1) d β)
    nlinarith
  have : (0 : ℝ) < Δ * (cvec (lexObj H c) ⬝ᵥ v - cvec (lexObj H c) ⬝ᵥ w) := by
    rw [hX]; exact_mod_cast hpos
  have := pos_of_mul_pos_right this hΔr.le
  linarith

/-- The perturbed objective separates distinct small points. -/
theorem lexObj_ne {H : ℕ} {v w : Fin d → ℝ} (hv : IsSmall H v) (hw : IsSmall H w)
    (c : Fin d → ℤ) (hvw : v ≠ w) : cvec (lexObj H c) ⬝ᵥ v ≠ cvec (lexObj H c) ⬝ᵥ w := by
  intro heq
  obtain ⟨Δ, hΔ, α, β, hβ, -, hβv, hX⟩ := lexObj_diff hv hw c
  have hX0 : (2 * (H : ℤ) ^ 2 + 1) ^ d * α + digits (2 * (H : ℤ) ^ 2 + 1) d β = 0 := by
    have : (((2 * (H : ℤ) ^ 2 + 1) ^ d * α + digits (2 * (H : ℤ) ^ 2 + 1) d β : ℤ) : ℝ) = 0 := by
      rw [← hX, heq, sub_self, mul_zero]
    exact_mod_cast this
  have hdig := abs_digits_lt (T := 2 * (H : ℤ) ^ 2 + 1) (by positivity) (by linarith) d β hβ
  have hTd : 0 < (2 * (H : ℤ) ^ 2 + 1) ^ d := by positivity
  have hα0 : α = 0 := by
    by_contra hα
    have h1 : (2 * (H : ℤ) ^ 2 + 1) ^ d ≤ |(2 * (H : ℤ) ^ 2 + 1) ^ d * α| := by
      rw [abs_mul, abs_of_pos hTd]
      exact le_mul_of_one_le_right hTd.le (Int.one_le_abs hα)
    have h2 : (2 * (H : ℤ) ^ 2 + 1) ^ d * α = -digits (2 * (H : ℤ) ^ 2 + 1) d β := by linarith
    rw [h2, abs_neg] at h1
    linarith
  rw [hα0, mul_zero, zero_add] at hX0
  have hall := digits_eq_zero (T := 2 * (H : ℤ) ^ 2 + 1) (by positivity) (by linarith) d β hβ hX0
  apply hvw
  ext j
  have := hβv j
  rw [hall j, Int.cast_zero] at this
  have hΔr : (Δ : ℝ) ≠ 0 := by exact_mod_cast hΔ.ne'
  have := (mul_eq_zero.mp this).resolve_left hΔr
  linarith

/-- **The unique optimal vertex.** On a nonempty bounded rational polyhedron, the perturbed
objective `c' = lexObj H c` (with `H ≥ (d m U²)^d`) has a unique maximizing vertex `v`, and `v`
maximizes `c` on the whole polyhedron. -/
theorem exists_unique_lex_max {C : Fin m → Fin d → ℤ} {b : Fin m → ℤ} {U : ℕ}
    (hC : ∀ i j, |C i j| ≤ U) (hb : ∀ i, |b i| ≤ U)
    (hbdd : ∃ R : ℝ, ∀ x ∈ polyhedron C b, ∀ j, |x j| ≤ R)
    (hne : (polyhedron C b).Nonempty) {H : ℕ} (hH : vertexBound d m U ≤ H) (c : Fin d → ℤ) :
    ∃ v ∈ (polyhedron C b).extremePoints ℝ,
      (∀ w ∈ (polyhedron C b).extremePoints ℝ, w ≠ v →
        cvec (lexObj H c) ⬝ᵥ w < cvec (lexObj H c) ⬝ᵥ v) ∧
      ∀ x ∈ polyhedron C b, cvec c ⬝ᵥ x ≤ cvec c ⬝ᵥ v := by
  set ext := (polyhedron C b).extremePoints ℝ
  have hext : ext.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := convexHull_extremePoints hC hb hbdd
    rw [show (polyhedron C b).extremePoints ℝ = ∅ from h, convexHull_empty] at this
    exact hne.ne_empty this.symm
  obtain ⟨v, hv, hmax⟩ := Set.exists_max_image ext (fun x => cvec (lexObj H c) ⬝ᵥ x)
    (finite_extremePoints hC hb) hext
  have hsv := (isSmall_of_extreme hC hb hv).mono hH
  refine ⟨v, hv, fun w hw hwv => ?_, fun x hx => ?_⟩
  · exact lt_of_le_of_ne (hmax w hw)
      (lexObj_ne ((isSmall_of_extreme hC hb hw).mono hH) hsv c hwv)
  · have hvert : ∀ w ∈ ext, cvec c ⬝ᵥ w ≤ cvec c ⬝ᵥ v := fun w hw => by
      by_contra hlt
      have := lexObj_lt ((isSmall_of_extreme hC hb hw).mono hH) hsv (not_le.mp hlt)
      exact absurd (hmax w hw) (not_le.mpr this)
    rw [← convexHull_extremePoints hC hb hbdd] at hx
    have hconv : Convex ℝ {x : Fin d → ℝ | cvec c ⬝ᵥ x ≤ cvec c ⬝ᵥ v} := by
      intro y hy z hz s r hs hr hsr
      simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hy hz ⊢
      have := mul_le_mul_of_nonneg_left hy hs
      have := mul_le_mul_of_nonneg_left hz hr
      have h3 : s * cvec c ⬝ᵥ v + r * cvec c ⬝ᵥ v = cvec c ⬝ᵥ v := by rw [← add_mul, hsr, one_mul]
      linarith
    exact convexHull_min (t := {x : Fin d → ℝ | cvec c ⬝ᵥ x ≤ cvec c ⬝ᵥ v}) hvert hconv hx

end Ellipsoid
