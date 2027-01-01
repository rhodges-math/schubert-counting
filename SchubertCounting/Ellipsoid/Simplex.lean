module

public import SchubertCounting.Ellipsoid.Vertices

/-!
# Full-dimensional polyhedra contain large simplices at every vertex

Let `P` be a bounded rational polyhedron with nonempty interior and let `v` be a vertex. The
differences `w − v` of the vertices `w` span `ℝ^d`: every point `x` of `P` has `x − v` in their
span (since `P` is the hull of its vertices), and the points near an interior point fill a
neighbourhood. Choosing a basis among them gives vertices `w₁, …, w_d` such that the matrix `M`
with columns `wⱼ − v` is invertible. Its columns have denominators at most `H²`, so
`|det M| ≥ 1/H^{2d}` (`Ellipsoid.exists_simplex`), with `H = (d m U²)^d`.

This is the full-dimensional body that the ellipsoid method cannot shrink away.

## Main results

* `Ellipsoid.exists_simplex`: vertices `v + Mⱼ` with `1 ≤ |det M| H^{2d}`.
-/

@[expose] public section

namespace Ellipsoid

open Matrix

variable {d m : ℕ}

/-- The differences of the vertices with a fixed vertex span `ℝ^d` when the polyhedron has
nonempty interior. -/
theorem span_vertex_sub_eq_top {C : Fin m → Fin d → ℤ} {b : Fin m → ℤ} {U : ℕ}
    (hC : ∀ i j, |C i j| ≤ U) (hb : ∀ i, |b i| ≤ U)
    (hbdd : ∃ R : ℝ, ∀ x ∈ polyhedron C b, ∀ j, |x j| ≤ R)
    (hint : (interior (polyhedron C b)).Nonempty) (v : Fin d → ℝ) :
    Submodule.span ℝ ((fun w => w - v) '' (polyhedron C b).extremePoints ℝ) = ⊤ := by
  set S := Submodule.span ℝ ((fun w => w - v) '' (polyhedron C b).extremePoints ℝ)
  have hP : ∀ x ∈ polyhedron C b, x - v ∈ S := by
    intro x hx
    rw [← convexHull_extremePoints hC hb hbdd] at hx
    have hconv : Convex ℝ {x : Fin d → ℝ | x - v ∈ S} := by
      intro y hy z hz s r hs hr hsr
      have : s • y + r • z - v = s • (y - v) + r • (z - v) := by
        ext j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (v j) * hsr
      simp only [Set.mem_ofPred_eq] at hy hz ⊢
      rw [this]
      exact S.add_mem (S.smul_mem _ hy) (S.smul_mem _ hz)
    have hsub : (polyhedron C b).extremePoints ℝ ⊆ {x : Fin d → ℝ | x - v ∈ S} :=
      fun w hw => Submodule.subset_span ⟨w, hw, rfl⟩
    exact convexHull_min hsub hconv hx
  obtain ⟨y, hy⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  refine eq_top_iff.mpr fun e _ => ?_
  set t := ε / (2 * (‖e‖ + 1))
  have ht : 0 < t := by positivity
  have hmem : y + t • e ∈ polyhedron C b := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    calc t * ‖e‖ < t * (‖e‖ + 1) := by nlinarith
      _ = ε / 2 := by simp only [t]; field_simp
      _ < ε := by linarith
  have h1 := hP _ hmem
  have h2 := hP y (interior_subset hy)
  have h3 : t • e ∈ S := by
    have := S.sub_mem h1 h2
    rwa [show y + t • e - v - (y - v) = t • e by abel] at this
  have := S.smul_mem t⁻¹ h3
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this

/-- **A large simplex at every vertex.** For a bounded rational polyhedron with nonempty interior
and a vertex `v`, there is a matrix `M` whose columns `Mⱼ` make `v + Mⱼ` vertices and whose
determinant satisfies `1 ≤ |det M| H^{2d}`, `H = (d m U²)^d`. -/
theorem exists_simplex {C : Fin m → Fin d → ℤ} {b : Fin m → ℤ} {U : ℕ}
    (hC : ∀ i j, |C i j| ≤ U) (hb : ∀ i, |b i| ≤ U)
    (hbdd : ∃ R : ℝ, ∀ x ∈ polyhedron C b, ∀ j, |x j| ≤ R)
    (hint : (interior (polyhedron C b)).Nonempty) {v : Fin d → ℝ}
    (hv : v ∈ (polyhedron C b).extremePoints ℝ) :
    ∃ M : Matrix (Fin d) (Fin d) ℝ, (∀ j, v + M.col j ∈ (polyhedron C b).extremePoints ℝ) ∧
      1 ≤ |M.det| * (vertexBound d m U : ℝ) ^ (2 * d) := by
  classical
  set ext := (polyhedron C b).extremePoints ℝ
  have htop := span_vertex_sub_eq_top hC hb hbdd hint v
  obtain ⟨B, hBsub, hBspan, hli⟩ :=
    exists_linearIndependent ℝ ((fun w => w - v) '' ext)
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : B → Fin d → ℝ)) := by
    rw [Subtype.range_coe, hBspan, htop]
  set basis := Module.Basis.mk hli hsp
  set e := (Pi.basisFun ℝ (Fin d)).indexEquiv basis
  set M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (e j : Fin d → ℝ) i
  have hcol : ∀ j, M.col j = (e j : Fin d → ℝ) := fun j => rfl
  have hw : ∀ j, ∃ w ∈ ext, w - v = M.col j := fun j => by
    obtain ⟨w, hw, hwe⟩ := hBsub (e j).2
    exact ⟨w, hw, by rw [hcol]; exact hwe⟩
  choose w hwext hwv using hw
  have hvert : ∀ j, v + M.col j = w j := fun j => by rw [← hwv j]; abel
  refine ⟨M, fun j => (hvert j).symm ▸ hwext j, ?_⟩
  have hMunit : IsUnit M := by
    rw [← linearIndependent_col_iff_isUnit]
    have : M.col = (↑) ∘ e := funext hcol
    rw [this]
    exact hli.comp e e.injective
  have hdet0 : M.det ≠ 0 := ((isUnit_iff_isUnit_det M).mp hMunit).ne_zero
  -- denominators
  obtain ⟨D, hD, hDH, N, -, hN⟩ := isSmall_of_extreme hC hb hv
  have hsw := fun j => isSmall_of_extreme hC hb (hwext j)
  choose Dj hDj hDjH Nj _ hNj using hsw
  set Z : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => D * Nj j i - Dj j * N i
  have hMZ : M = (Z.map (Int.castRingHom ℝ)) * diagonal fun j => 1 / ((D : ℝ) * Dj j) := by
    ext i j
    rw [mul_diagonal]
    have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have hDjr : (Dj j : ℝ) ≠ 0 := by exact_mod_cast (hDj j).ne'
    have hij : M i j = w j i - v i := by
      have := congrFun (hwv j) i
      simpa [Matrix.col] using this.symm
    rw [hij, hNj j i, hN i]
    simp only [Z, Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom]
    push_cast
    field_simp
  have hdetM : M.det = (Z.det : ℝ) * ∏ j, (1 / ((D : ℝ) * Dj j)) := by
    rw [hMZ, det_mul, det_diagonal, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have hZ0 : Z.det ≠ 0 := by
    intro h; apply hdet0; rw [hdetM, h]; simp
  have hZ1 : (1 : ℝ) ≤ |(Z.det : ℝ)| := by
    have : (1 : ℤ) ≤ |Z.det| := Int.one_le_abs hZ0
    exact_mod_cast this
  have hH : ∏ j, ((D : ℝ) * Dj j) ≤ (vertexBound d m U : ℝ) ^ (2 * d) := by
    have hle : ∀ j, (D : ℝ) * Dj j ≤ (vertexBound d m U : ℝ) ^ 2 := fun j => by
      have h1 : (D : ℝ) ≤ vertexBound d m U := by exact_mod_cast hDH
      have h2 : (Dj j : ℝ) ≤ vertexBound d m U := by exact_mod_cast hDjH j
      have h3 : (0 : ℝ) ≤ Dj j := by exact_mod_cast (hDj j).le
      rw [sq]; exact mul_le_mul h1 h2 h3 (by linarith [show (0 : ℝ) < D by exact_mod_cast hD])
    calc ∏ j, ((D : ℝ) * Dj j) ≤ ∏ _j : Fin d, (vertexBound d m U : ℝ) ^ 2 :=
          Finset.prod_le_prod₀ (fun j _ => by
            have : (0 : ℝ) < D := by exact_mod_cast hD
            have : (0 : ℝ) < Dj j := by exact_mod_cast hDj j
            positivity) (fun j _ => hle j)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hprodpos : 0 < ∏ j, ((D : ℝ) * Dj j) := Finset.prod_pos fun j _ => by
    have : (0 : ℝ) < D := by exact_mod_cast hD
    have : (0 : ℝ) < Dj j := by exact_mod_cast hDj j
    positivity
  rw [hdetM, abs_mul, Finset.prod_div_distrib, Finset.prod_const_one,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / ∏ j, ((D : ℝ) * Dj j))]
  calc (1 : ℝ) ≤ |(Z.det : ℝ)| := hZ1
    _ = |(Z.det : ℝ)| * (1 / ∏ j, ((D : ℝ) * Dj j)) * ∏ j, ((D : ℝ) * Dj j) := by
        field_simp
    _ ≤ |(Z.det : ℝ)| * (1 / ∏ j, ((D : ℝ) * Dj j)) * (vertexBound d m U : ℝ) ^ (2 * d) :=
        mul_le_mul_of_nonneg_left hH (by positivity)

end Ellipsoid
