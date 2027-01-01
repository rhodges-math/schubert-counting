module

public import SchubertCounting.Ellipsoid.Polyhedron
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge

/-!
# Bounded rational polyhedra are hulls of small vertices

Let `P = {x | C x ≤ b}` be bounded, with `m` integer rows and entries at most `U`, and let
`H = (d m U²)^d`. Its extreme points are finitely many small points
(`Ellipsoid.finite_extremePoints`), `P` is their convex hull by the Krein–Milman theorem
(`Ellipsoid.convexHull_extremePoints`), and so every point of `P` has coordinates at most `H`
(`Ellipsoid.abs_le_of_mem`).

**Sharpness.** If an integer objective `c` has a unique maximizing vertex `v`, the value gap to
any other vertex is at least `1/H²` (`Ellipsoid.gap_of_isSmall`), and every point `x` of `P`
satisfies `‖x − v‖ ≤ 2H³ (c·v − c·x)` in the maximum norm (`Ellipsoid.norm_sub_le_gap`). This is
what lets a nearly optimal point be rounded to the optimal vertex.

## Main results

* `Ellipsoid.convexHull_extremePoints`, `Ellipsoid.finite_extremePoints`,
  `Ellipsoid.abs_le_of_mem`.
* `Ellipsoid.norm_sub_le_gap`: sharpness at a unique optimal vertex.
-/

@[expose] public section

namespace Ellipsoid

open Matrix

variable {d m : ℕ}

/-- An integer vector as a real vector. -/
def cvec (c : Fin d → ℤ) : Fin d → ℝ := fun j => (c j : ℝ)

/-- There are finitely many small points. -/
theorem finite_isSmall (H : ℕ) : {x : Fin d → ℝ | IsSmall H x}.Finite := by
  classical
  set S : Finset (ℤ × (Fin d → ℤ)) :=
    Finset.Icc (-(H : ℤ)) H ×ˢ Fintype.piFinset fun _ => Finset.Icc (-(H : ℤ)) H
  refine (S.finite_toSet.image fun p => fun j => (p.2 j : ℝ) / p.1).subset ?_
  rintro x ⟨D, hD, hDH, N, hN, hx⟩
  refine ⟨(D, N), ?_, funext hx |>.symm⟩
  simp only [S, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc,
    Fintype.mem_piFinset]
  exact ⟨⟨by omega, hDH⟩, fun j => abs_le.mp (hN j)⟩

/-- Polyhedra are closed. -/
theorem isClosed_polyhedron (C : Fin m → Fin d → ℤ) (b : Fin m → ℤ) :
    IsClosed (polyhedron C b) := by
  have : polyhedron C b = ⋂ i, {x | row C i ⬝ᵥ x ≤ b i} := by ext; simp [polyhedron]
  rw [this]
  exact isClosed_iInter fun i =>
    isClosed_le (continuous_const.dotProduct continuous_id) continuous_const

/-- The extreme points of a rational polyhedron are finitely many. -/
theorem finite_extremePoints {C : Fin m → Fin d → ℤ} {b : Fin m → ℤ} {U : ℕ}
    (hC : ∀ i j, |C i j| ≤ U) (hb : ∀ i, |b i| ≤ U) :
    ((polyhedron C b).extremePoints ℝ).Finite :=
  (finite_isSmall (vertexBound d m U)).subset fun _ hx => isSmall_of_extreme hC hb hx

/-- **Krein–Milman for bounded rational polyhedra.** A bounded rational polyhedron is the convex
hull of its extreme points. -/
theorem convexHull_extremePoints {C : Fin m → Fin d → ℤ} {b : Fin m → ℤ} {U : ℕ}
    (hC : ∀ i j, |C i j| ≤ U) (hb : ∀ i, |b i| ≤ U)
    (hbdd : ∃ R : ℝ, ∀ x ∈ polyhedron C b, ∀ j, |x j| ≤ R) :
    convexHull ℝ ((polyhedron C b).extremePoints ℝ) = polyhedron C b := by
  obtain ⟨R, hR⟩ := hbdd
  have hcomp : IsCompact (polyhedron C b) := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_polyhedron C b) ?_
    refine (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).mpr ⟨max R 0, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    exact fun j => (Real.norm_eq_abs _ ▸ hR x hx j).trans (le_max_left _ _)
  have h := closure_convexHull_extremePoints hcomp (convex_polyhedron C b)
  have hcl : IsClosed (convexHull ℝ ((polyhedron C b).extremePoints ℝ)) :=
    (Set.Finite.isCompact_convexHull ℝ (finite_extremePoints hC hb)).isClosed
  rwa [hcl.closure_eq] at h

/-- Every point of a bounded rational polyhedron has coordinates at most `(d m U²)^d`. -/
theorem abs_le_of_mem {C : Fin m → Fin d → ℤ} {b : Fin m → ℤ} {U : ℕ}
    (hC : ∀ i j, |C i j| ≤ U) (hb : ∀ i, |b i| ≤ U)
    (hbdd : ∃ R : ℝ, ∀ x ∈ polyhedron C b, ∀ j, |x j| ≤ R) {x : Fin d → ℝ}
    (hx : x ∈ polyhedron C b) (j : Fin d) : |x j| ≤ vertexBound d m U := by
  rw [← convexHull_extremePoints hC hb hbdd] at hx
  have hsub : (polyhedron C b).extremePoints ℝ ⊆ Metric.closedBall 0 (vertexBound d m U) := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
    exact fun k => (Real.norm_eq_abs _).symm ▸ (isSmall_of_extreme hC hb hv).abs_le k
  have := convexHull_min hsub (convex_closedBall 0 _) hx
  rw [Metric.mem_closedBall, dist_zero_right] at this
  exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm x j).trans this

/-- The value of an integer objective at a small point is a quotient by its denominator. -/
theorem cvec_dotProduct_of_isSmall {H : ℕ} {v : Fin d → ℝ} (c : Fin d → ℤ) (hv : IsSmall H v) :
    ∃ D : ℤ, 0 < D ∧ D ≤ H ∧ ∃ α : ℤ, cvec c ⬝ᵥ v = α / D := by
  obtain ⟨D, hD, hDH, N, -, hN⟩ := hv
  refine ⟨D, hD, hDH, ∑ j, c j * N j, ?_⟩
  simp only [dotProduct, cvec, hN]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Value gap.** Two small points with different values of an integer objective differ in
value by at least `1/H²`. -/
theorem gap_of_isSmall {H : ℕ} {c : Fin d → ℤ} {v w : Fin d → ℝ} (hv : IsSmall H v)
    (hw : IsSmall H w) (h : cvec c ⬝ᵥ w < cvec c ⬝ᵥ v) :
    1 / (H : ℝ) ^ 2 ≤ cvec c ⬝ᵥ v - cvec c ⬝ᵥ w := by
  obtain ⟨D, hD, hDH, α, hα⟩ := cvec_dotProduct_of_isSmall c hv
  obtain ⟨D', hD', hDH', β, hβ⟩ := cvec_dotProduct_of_isSmall c hw
  rw [hα, hβ] at h ⊢
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hDr' : (0 : ℝ) < D' := by exact_mod_cast hD'
  have hint : (1 : ℤ) ≤ α * D' - β * D := by
    have : (β : ℝ) * D < α * D' := by
      rw [div_lt_div_iff₀ hDr' hDr] at h; linarith
    have : β * D < α * D' := by exact_mod_cast this
    omega
  have hint' : (1 : ℝ) ≤ α * D' - β * D := by exact_mod_cast hint
  have hH : (D : ℝ) * D' ≤ (H : ℝ) ^ 2 := by
    have h1 : (D : ℝ) ≤ H := by exact_mod_cast hDH
    have h2 : (D' : ℝ) ≤ H := by exact_mod_cast hDH'
    rw [sq]; exact mul_le_mul h1 h2 hDr'.le (by linarith)
  have hH1 : (1 : ℝ) ≤ H := by
    have : (1 : ℤ) ≤ H := by omega
    exact_mod_cast this
  have heq : (α : ℝ) / D - β / D' = (α * D' - β * D) / (D * D') := by field_simp
  rw [heq, div_le_div_iff₀ (by positivity) (mul_pos hDr hDr')]
  nlinarith

/-- **Sharpness at a unique optimal vertex.** If the vertex `v` of a bounded rational polyhedron
is the unique maximizer of the integer objective `c` among the vertices, then every point `x` of
the polyhedron satisfies `‖x − v‖ ≤ 2H³ (c·v − c·x)` for every `H ≥ (d m U²)^d`. -/
theorem norm_sub_le_gap {C : Fin m → Fin d → ℤ} {b : Fin m → ℤ} {U : ℕ}
    (hC : ∀ i j, |C i j| ≤ U) (hb : ∀ i, |b i| ≤ U)
    (hbdd : ∃ R : ℝ, ∀ x ∈ polyhedron C b, ∀ j, |x j| ≤ R) {Hb : ℕ} (hH : vertexBound d m U ≤ Hb)
    {c : Fin d → ℤ} {v : Fin d → ℝ}
    (hv : v ∈ (polyhedron C b).extremePoints ℝ)
    (huniq : ∀ w ∈ (polyhedron C b).extremePoints ℝ, w ≠ v → cvec c ⬝ᵥ w < cvec c ⬝ᵥ v)
    {x : Fin d → ℝ} (hx : x ∈ polyhedron C b) :
    ‖x - v‖ ≤ 2 * (Hb : ℝ) ^ 3 * (cvec c ⬝ᵥ v - cvec c ⬝ᵥ x) := by
  set H : ℝ := (Hb : ℝ)
  set K := 2 * H ^ 3
  set t : Set (Fin d → ℝ) := {y | ‖y - v‖ ≤ K * (cvec c ⬝ᵥ v - cvec c ⬝ᵥ y)}
  have hsv := (isSmall_of_extreme hC hb hv).mono hH
  have hH1 : (1 : ℝ) ≤ H := by
    obtain ⟨D, hD, hDH, -⟩ := hsv
    have : (1 : ℤ) ≤ (Hb : ℤ) := by omega
    simp only [H]; exact_mod_cast this
  have hconv : Convex ℝ t := by
    intro y hy z hz s r hs hr hsr
    simp only [t, Set.mem_ofPred_eq] at hy hz ⊢
    have : s • y + r • z - v = s • (y - v) + r • (z - v) := by
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (v j) * hsr
    rw [this, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc ‖s • (y - v) + r • (z - v)‖ ≤ s * ‖y - v‖ + r * ‖z - v‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg hr]
      _ ≤ s * (K * (cvec c ⬝ᵥ v - cvec c ⬝ᵥ y)) + r * (K * (cvec c ⬝ᵥ v - cvec c ⬝ᵥ z)) :=
          add_le_add (mul_le_mul_of_nonneg_left hy hs) (mul_le_mul_of_nonneg_left hz hr)
      _ = K * (cvec c ⬝ᵥ v - (s * cvec c ⬝ᵥ y + r * cvec c ⬝ᵥ z)) := by
          have : cvec c ⬝ᵥ v = s * cvec c ⬝ᵥ v + r * cvec c ⬝ᵥ v := by
            rw [← add_mul, hsr, one_mul]
          linear_combination (-K) * this
  have hsub : (polyhedron C b).extremePoints ℝ ⊆ t := by
    intro w hw
    simp only [t, Set.mem_ofPred_eq]
    by_cases hwv : w = v
    · subst hwv; simp
    have hsw := (isSmall_of_extreme hC hb hw).mono hH
    have hgap := gap_of_isSmall hsv hsw (huniq w hw hwv)
    have hnorm : ‖w - v‖ ≤ 2 * H := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      have := hsw.abs_le j; have := hsv.abs_le j
      calc |w j - v j| ≤ |w j| + |v j| := abs_sub _ _
        _ ≤ 2 * H := by linarith
    calc ‖w - v‖ ≤ 2 * H := hnorm
      _ = K * (1 / H ^ 2) := by simp only [K]; field_simp
      _ ≤ K * (cvec c ⬝ᵥ v - cvec c ⬝ᵥ w) :=
          mul_le_mul_of_nonneg_left hgap (by positivity)
  rw [← convexHull_extremePoints hC hb hbdd] at hx
  exact convexHull_min hsub hconv hx

end Ellipsoid
