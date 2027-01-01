module

public import SchubertCounting.Ellipsoid.Run
public import SchubertCounting.Ellipsoid.DetBound
public import SchubertCounting.Ellipsoid.Simplex

/-!
# A long run finds a nearly optimal point

Let `P` be a bounded rational polyhedron with nonempty interior, coordinates at most `R`, and
a bound `H` at least the vertex bound (`Ellipsoid.vertexBound`), and let the vertex `v` maximize
the integer objective `c` on `P`. Start a run of the sliding-objective ellipsoid method
(`Ellipsoid.RunStep`) at the ball `E(d R² I, 0) ⊇ P`. If the number of steps `K` is so large that

`(4d)^d F^K (d R²)^d < (λ^{2d}) / H^{4d}`, with `λ = η/(η + 2 H L)` and `L = Σ |cᵢ|`,

where `F` is the determinant factor per step (`Ellipsoid.runFactor`), then some centre of the run
lies in `P` and has value at least `c·v − η` (`Ellipsoid.run_finds`).

Proof: otherwise the set `S = {x ∈ P | c·x ≥ c·v − η}` stays inside every ellipsoid
(`Ellipsoid.run_contains`). It contains `v` and the points `v + λ (wⱼ − v)` for the vertices `wⱼ`
of `Ellipsoid.exists_simplex`, so `det A_K ≥ λ^{2d} det(M)²/(4d)^d ≥ λ^{2d}/((4d)^d H^{4d})`
(`Ellipsoid.sq_det_le`), against `det A_K ≤ F^K det A₀` (`Ellipsoid.run_inv`).

## Main results

* `Ellipsoid.run_finds`.
-/

@[expose] public section

namespace Ellipsoid

open Matrix

variable {d m : ℕ}

/-- **A long run finds a nearly optimal point of `P`.** -/
theorem run_finds (hd : 2 ≤ d) {C : Fin m → Fin d → ℤ} {b : Fin m → ℤ} {U : ℕ}
    (hC : ∀ i j, |C i j| ≤ U) (hb : ∀ i, |b i| ≤ U) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ x ∈ polyhedron C b, ∀ j, |x j| ≤ R) (hint : (interior (polyhedron C b)).Nonempty)
    {Hb : ℕ} (hH : vertexBound d m U ≤ Hb) {c : Fin d → ℤ} {v : Fin d → ℝ}
    (hv : v ∈ (polyhedron C b).extremePoints ℝ) {μ ε δ η : ℝ} {K : ℕ} (hη : 0 < η) (hμ : 1 ≤ μ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hround : (1 + δ) ^ 2 ≤ μ - d * ε / (lamRatio d * (lamRatio d ^ K * (d * R ^ 2))))
    (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (a : ℕ → Fin d → ℝ)
    (hA₀ : A 0 = ((d : ℝ) * R ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) (ha₀ : a 0 = 0)
    (hstep : ∀ k < K, RunStep (polyhedron C b) (cvec c) μ ε δ
      (lamRatio d ^ k * (d * R ^ 2)) (A k) (a k) (A (k + 1)) (a (k + 1)))
    (hK : (4 * d) ^ d * (runFactor d K μ ε (d * R ^ 2) ^ K * ((d : ℝ) * R ^ 2) ^ d) <
      (η / (η + 2 * Hb * ∑ i, |(c i : ℝ)|)) ^ (2 * d) / (Hb : ℝ) ^ (4 * d)) :
    ∃ k < K, a k ∈ polyhedron C b ∧ cvec c ⬝ᵥ v - η ≤ cvec c ⬝ᵥ a k := by
  classical
  set P := polyhedron C b
  set H : ℝ := (Hb : ℝ)
  set L : ℝ := ∑ i, |(c i : ℝ)|
  have hD := two_le_cast hd
  have hbdd : ∃ R' : ℝ, ∀ x ∈ P, ∀ j, |x j| ≤ R' := ⟨R, hR⟩
  have hsv := (isSmall_of_extreme hC hb hv).mono hH
  have hH1 : (1 : ℝ) ≤ H := by
    obtain ⟨D, hD0, hDH, -⟩ := hsv
    have : (1 : ℤ) ≤ (Hb : ℤ) := by omega
    simp only [H]; exact_mod_cast this
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => abs_nonneg _
  by_contra hno
  push Not at hno
  set S := {x | x ∈ P ∧ cvec c ⬝ᵥ v - η ≤ cvec c ⬝ᵥ x}
  have hlam₀ : (0 : ℝ) < d * R ^ 2 := by positivity
  have hA₀s : (A 0)ᵀ = A 0 := by rw [hA₀, transpose_smul, transpose_one]
  have hA₀l : ∀ u, (d * R ^ 2) * (u ⬝ᵥ u) ≤ form (A 0) u := fun u => by
    rw [hA₀, form, bil_smul_mat, bil_one]
  have hS₀ : S ⊆ ellipsoid (A 0) (a 0) := by
    intro x hx
    rw [hA₀, ha₀]
    apply mem_ellipsoid_smul_one
    rw [sub_zero]
    calc x ⬝ᵥ x = ∑ j, x j * x j := rfl
      _ ≤ ∑ _j : Fin d, R ^ 2 := Finset.sum_le_sum fun j _ => by
          rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hR x hx.1 j) 2
      _ = d * R ^ 2 := by simp
  have hbetter : ∀ k < K, a k ∈ P → ∀ x ∈ S, cvec c ⬝ᵥ a k ≤ cvec c ⬝ᵥ x := by
    intro k hk hak x hx
    have := hno k hk hak
    linarith [hx.2]
  have hcont := run_contains hd hlam₀ hμ hε hδ hround A a hA₀s hA₀l hstep (S := S)
    (fun x hx => hx.1) hS₀ hbetter K le_rfl
  obtain ⟨hKs, hKl, hKdet⟩ := run_inv hd hlam₀ hμ hε hδ hround A a hA₀s hA₀l hstep K le_rfl
  have hlamK : 0 < lamRatio d ^ K * (d * R ^ 2) := by
    have := lamRatio_pos hd; positivity
  have hpd := posDef_of_form_ge hKs hlamK hKl
  obtain ⟨M, hMv, hMdet⟩ := exists_simplex hC hb hbdd hint hv
  replace hMdet : 1 ≤ |M.det| * H ^ (2 * d) := by
    refine hMdet.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
      (abs_nonneg _))
    simp only [H]; exact_mod_cast hH
  set lam := η / (η + 2 * H * L)
  have hlam : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  -- the simplex lies in `S`
  have hvS : v ∈ S := ⟨hv.1, by linarith⟩
  have hcolS : ∀ j, v + (lam • M).col j ∈ S := by
    intro j
    set w := v + M.col j
    have hw := hMv j
    have hsw := (isSmall_of_extreme hC hb hw).mono hH
    have hpt : v + (lam • M).col j = (1 - lam) • v + lam • w := by
      ext i
      simp only [w, Matrix.col, Pi.add_apply, Pi.smul_apply, smul_eq_mul, transpose_apply,
        Matrix.smul_apply]
      ring
    refine ⟨?_, ?_⟩
    · rw [hpt]
      exact convex_polyhedron C b hv.1 hw.1 (by linarith) hlam.le (by ring)
    · have hgap : cvec c ⬝ᵥ v - cvec c ⬝ᵥ w ≤ 2 * H * L := by
        rw [← dotProduct_sub]
        calc cvec c ⬝ᵥ (v - w) ≤ ∑ i, |(c i : ℝ)| * (2 * H) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 := hsv.abs_le i
              have h2 := hsw.abs_le i
              calc cvec c i * (v - w) i ≤ |cvec c i * (v - w) i| := le_abs_self _
                _ = |(c i : ℝ)| * |v i - w i| := by rw [abs_mul]; rfl
                _ ≤ |(c i : ℝ)| * (2 * H) := by
                    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                    have := abs_sub (v i) (w i)
                    linarith
          _ = 2 * H * L := by rw [← Finset.sum_mul]; ring
      have hval : cvec c ⬝ᵥ (v + (lam • M).col j) =
          cvec c ⬝ᵥ v - lam * (cvec c ⬝ᵥ v - cvec c ⬝ᵥ w) := by
        rw [hpt, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      have hlamgap : lam * (cvec c ⬝ᵥ v - cvec c ⬝ᵥ w) ≤ η := by
        rcases le_or_gt (cvec c ⬝ᵥ v - cvec c ⬝ᵥ w) 0 with h | h
        · nlinarith
        · calc lam * (cvec c ⬝ᵥ v - cvec c ⬝ᵥ w) ≤ lam * (2 * H * L) :=
                mul_le_mul_of_nonneg_left hgap hlam.le
            _ ≤ η := by
                simp only [lam]
                rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
                nlinarith
      rw [hval]; linarith
  have hsq := sq_det_le hKs hpd (lam • M) (hcont hvS) (fun j => hcont (hcolS j))
  rw [det_smul, Fintype.card_fin] at hsq
  have hdetA₀ : (A 0).det = ((d : ℝ) * R ^ 2) ^ d := by
    rw [hA₀, det_smul, det_one, Fintype.card_fin, mul_one]
  rw [hdetA₀] at hKdet
  -- combine
  have hM2 : 1 / H ^ (4 * d) ≤ M.det ^ 2 := by
    have h1 : 1 ≤ (|M.det| * H ^ (2 * d)) ^ 2 := by nlinarith
    rw [mul_pow, sq_abs, ← pow_mul] at h1
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ M.det ^ 2 * H ^ (2 * d * 2) := h1
      _ = M.det ^ 2 * H ^ (4 * d) := by ring_nf
  have hlow : lam ^ (2 * d) / H ^ (4 * d) ≤ (lam ^ d * M.det) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm d 2, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hM2 (by positivity)
  have h4d : (0 : ℝ) ≤ (4 * d) ^ d := by positivity
  have := hlow.trans (hsq.trans (mul_le_mul_of_nonneg_left hKdet h4d))
  exact absurd hK (not_lt.mpr this)

end Ellipsoid
