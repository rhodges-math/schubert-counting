module

public import SchubertCounting.Ellipsoid.Params

/-!
# Sizes along a run

If the blow-up of one step is at most `2` (`(μ + dε/λ*) · d²/(d² − 1) ≤ 2`), then along a run
started at `A₀ ≤ λ₀ I` and `a₀ = 0` the forms grow at most by `2` per step, and each centre
coordinate moves by at most `2 √(2^k λ₀)` per step (`Ellipsoid.run_size`). The parameters of
`Ellipsoid.Params` satisfy the blow-up condition (`Ellipsoid.par_fac`). These bounds give the
word width of the dyadic run.

## Main results

* `Ellipsoid.run_size`, `Ellipsoid.par_fac`.
-/

@[expose] public section

namespace Ellipsoid

open Matrix

variable {d : ℕ}

/-- The chosen parameters blow up a form by at most `2` per step. -/
theorem par_fac (hd : 2 ≤ d) (K : ℕ) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    (parMu d + d * parEps d K lam₀ / (lamRatio d * (lamRatio d ^ K * lam₀))) * dil d ≤ 2 := by
  have hD := two_le_cast hd
  have hr := lamRatio_pos hd
  have hls : 0 < lamRatio d * (lamRatio d ^ K * lam₀) := by positivity
  have hx := parX_pos hd
  have hx1 := parX_le hd
  have he : (d : ℝ) * parEps d K lam₀ / (lamRatio d * (lamRatio d ^ K * lam₀)) = parX d / 2 := by
    unfold parEps parX
    field_simp
    ring
  rw [he]
  have hdil : dil d ≤ 4 / 3 := by
    unfold dil
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith
  have hdil0 := (dil_pos hd).le
  unfold parMu
  nlinarith

/-- One coordinate of `A g`, up to the factor `√(gᵀAg)`, is at most `√(A_ii)`. -/
theorem abs_mulVec_le {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A) (hpos : ∀ u, 0 ≤ form A u)
    (g : Fin d → ℝ) (i : Fin d) :
    |(A *ᵥ g) i| ≤ Real.sqrt (form A (Pi.single i 1)) * Real.sqrt (form A g) := by
  have he : (A *ᵥ g) i = bil A (Pi.single i 1) g := by
    rw [bil, single_one_dotProduct]
  rw [he, ← Real.sqrt_mul (hpos _), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (bil_sq_le hA hpos _ _)

/-- **Sizes along a run.** If every step blows a form up by at most `2`, then
`form A_k ≤ 2^k λ₀ |u|²` and `|a_k i| ≤ 2k √(2^k λ₀)`. -/
theorem run_size (hd : 2 ≤ d) {P : Set (Fin d → ℝ)} {c : Fin d → ℝ} {μ ε δ lam₀ : ℝ} {K : ℕ}
    (hlam₀ : 0 < lam₀) (hμ : 1 ≤ μ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hround : (1 + δ) ^ 2 ≤ μ - d * ε / (lamRatio d * (lamRatio d ^ K * lam₀)))
    (hfac : (μ + d * ε / (lamRatio d * (lamRatio d ^ K * lam₀))) * dil d ≤ 2)
    (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (a : ℕ → Fin d → ℝ) (hA₀s : (A 0)ᵀ = A 0)
    (hA₀ : ∀ u, lam₀ * (u ⬝ᵥ u) ≤ form (A 0) u) (hA₀u : ∀ u, form (A 0) u ≤ lam₀ * (u ⬝ᵥ u))
    (ha₀ : a 0 = 0)
    (hstep : ∀ k < K, RunStep P c μ ε δ (lamRatio d ^ k * lam₀) (A k) (a k) (A (k + 1))
      (a (k + 1))) :
    ∀ k ≤ K, (∀ u, form (A k) u ≤ 2 ^ k * lam₀ * (u ⬝ᵥ u)) ∧
      ∀ i, |a k i| ≤ 2 * k * Real.sqrt (2 ^ k * lam₀) := by
  have hr := lamRatio_pos hd
  have hr1 := lamRatio_le_one (d := d)
  have hD := two_le_cast hd
  have hinv := run_inv hd hlam₀ hμ hε hδ hround A a hA₀s hA₀ hstep
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun u => by simpa using hA₀u u, fun i => ?_⟩
    simp [ha₀]
  | succ k ih =>
    intro hk
    obtain ⟨hup, hctr⟩ := ih (by omega)
    obtain ⟨hs, hl, -⟩ := hinv k (by omega)
    obtain ⟨g, hg, -, -, Δ, t, hΔs, hΔ, ht, hA', ha'⟩ := hstep k (by omega)
    set lam := lamRatio d ^ k * lam₀
    have hlam : 0 < lam := by positivity
    have hlamK : lamRatio d ^ K * lam₀ ≤ lam := by
      apply mul_le_mul_of_nonneg_right _ hlam₀.le
      exact pow_le_pow_of_le_one hr.le hr1 (by omega)
    have hlam1 : lam ≤ lam₀ := by
      have := pow_le_one₀ hr.le hr1 (n := k)
      simp only [lam]; nlinarith
    have hls : ((d : ℝ) / (d + 1)) ^ 2 * lam = lamRatio d * lam := rfl
    have hround' : (1 + δ) ^ 2 ≤ μ - d * ε / (((d : ℝ) / (d + 1)) ^ 2 * lam) := by
      refine hround.trans (sub_le_sub_left ?_ _)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hlamK hr.le
    obtain ⟨-, -, -, hupper, -⟩ :=
      roundStep hd hs hlam hl hg hμ hε hδ hΔs hΔ ht hround' (a := a k)
    rw [← hA'] at hupper
    have hfk : (μ + d * ε / (((d : ℝ) / (d + 1)) ^ 2 * lam)) * dil d ≤ 2 := by
      refine le_trans ?_ hfac
      refine mul_le_mul_of_nonneg_right ?_ (dil_pos hd).le
      refine add_le_add_right (α := ℝ) ?_ μ
      rw [hls]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hlamK hr.le
    have hpos : ∀ u, 0 ≤ form (A k) u := fun u =>
      (mul_nonneg hlam.le (dotProduct_self_nonneg' u)).trans (hl u)
    have hup' : ∀ u, form (A (k + 1)) u ≤ 2 ^ (k + 1) * lam₀ * (u ⬝ᵥ u) := fun u => by
      have h1 := hupper u
      have h2 := hup u
      have h3 := hpos u
      have h4 : 0 ≤ μ + d * ε / (((d : ℝ) / (d + 1)) ^ 2 * lam) := by positivity
      calc form (A (k + 1)) u ≤ (μ + d * ε / (((d : ℝ) / (d + 1)) ^ 2 * lam)) * dil d *
            form (A k) u := h1
        _ ≤ 2 * form (A k) u := mul_le_mul_of_nonneg_right hfk h3
        _ ≤ 2 * (2 ^ k * lam₀ * (u ⬝ᵥ u)) := by linarith
        _ = 2 ^ (k + 1) * lam₀ * (u ⬝ᵥ u) := by ring
    refine ⟨hup', fun i => ?_⟩
    set r := Real.sqrt (2 ^ k * lam₀)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hrr : r ≤ Real.sqrt (2 ^ (k + 1) * lam₀) :=
      Real.sqrt_le_sqrt (by rw [pow_succ]; nlinarith [pow_pos (two_pos (α := ℝ)) k])
    have hgpos := form_pos_of_ge hlam hl hg
    have hsg := Real.sqrt_pos.mpr hgpos
    have hei : form (A k) (Pi.single i 1) ≤ 2 ^ k * lam₀ := by
      have := hup (Pi.single i 1)
      simpa [dotProduct_single] using this
    have hshift : |(1 / (((d : ℝ) + 1) * Real.sqrt (form (A k) g))) * (A k *ᵥ g) i| ≤ r := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have h1 := abs_mulVec_le hs hpos g i
      have h2 : Real.sqrt (form (A k) (Pi.single i 1)) ≤ r := Real.sqrt_le_sqrt hei
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      calc |(A k *ᵥ g) i| ≤ r * Real.sqrt (form (A k) g) :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
        _ ≤ r * (((d : ℝ) + 1) * Real.sqrt (form (A k) g)) := by
            apply mul_le_mul_of_nonneg_left _ hr0; nlinarith
    have hti : |t i| ≤ r := by
      have h1 : t i ^ 2 ≤ t ⬝ᵥ t := by
        rw [dotProduct]
        have := Finset.single_le_sum (f := fun j => t j * t j) (fun j _ => mul_self_nonneg (t j))
          (Finset.mem_univ i)
        simpa [sq] using this
      have h2 : δ ^ 2 * (lamRatio d * lam) ≤ 2 ^ k * lam₀ := by
        have : δ ^ 2 ≤ 1 := by nlinarith
        have : lamRatio d * lam ≤ lam₀ := by nlinarith
        have : lam₀ ≤ 2 ^ k * lam₀ := le_mul_of_one_le_left hlam₀.le (one_le_pow₀ (by norm_num))
        nlinarith [sq_nonneg δ]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (h1.trans (ht.trans h2))
    have hai : a (k + 1) i = a k i - (1 / (((d : ℝ) + 1) * Real.sqrt (form (A k) g))) *
        (A k *ᵥ g) i + t i := by
      rw [ha', cutCenter]; simp
    rw [hai]
    have h3 := hctr i
    have h4 : 2 * (k : ℝ) * r ≤ 2 * k * Real.sqrt (2 ^ (k + 1) * lam₀) :=
      mul_le_mul_of_nonneg_left hrr (by positivity)
    calc |a k i - (1 / (((d : ℝ) + 1) * Real.sqrt (form (A k) g))) * (A k *ᵥ g) i + t i|
        ≤ |a k i| + |(1 / (((d : ℝ) + 1) * Real.sqrt (form (A k) g))) * (A k *ᵥ g) i| +
          |t i| := by
          have := abs_sub (a k i) ((1 / (((d : ℝ) + 1) * Real.sqrt (form (A k) g))) *
            (A k *ᵥ g) i)
          have := abs_add_le (a k i - (1 / (((d : ℝ) + 1) * Real.sqrt (form (A k) g))) *
            (A k *ᵥ g) i) (t i)
          linarith
      _ ≤ 2 * k * r + r + r := by linarith
      _ ≤ 2 * ((k + 1 : ℕ) : ℝ) * Real.sqrt (2 ^ (k + 1) * lam₀) := by push_cast; nlinarith

end Ellipsoid
