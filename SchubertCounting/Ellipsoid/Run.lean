module

public import SchubertCounting.Ellipsoid.Step

/-!
# Runs of the sliding-objective ellipsoid method

A run maximizing a linear objective `c` over a set `P` with a separation oracle produces
ellipsoids `E(A_k, a_k)`. At step `k` the cut direction `g` is

* `−c` if the centre `a_k` lies in `P` (keep the points at least as good as `a_k`), and
* a separating direction otherwise: `g ≠ 0` and `g·x ≤ g·a_k` on `P`,

and the next ellipsoid is a rounded central cut (`Ellipsoid.RunStep`, `Ellipsoid.roundStep`)
with blow-up `μ`, entry error `ε` and centre error `δ`. The error bounds are taken against the
lower bound `λ_k = ((d/(d + 1))²)^k λ₀` of the form, which the step keeps (`Ellipsoid.run_inv`).

Along a run of `K` steps (`Ellipsoid.run_inv`):

* every `A_k` is symmetric and dominates `λ_k` times the identity;
* `det A_k ≤ F^k det A₀`, where `F` is the shrink factor of `Ellipsoid.runFactor`.

If moreover no centre in `P` is better than a set `S ⊆ P` on `c`, then `S` lies in every
ellipsoid of the run (`Ellipsoid.run_contains`). This is the invariant of the ellipsoid method
for optimization (Grötschel, Lovász and Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, §3.2 and §6.4).

## Main definitions

* `Ellipsoid.RunStep`: one step of the run.
* `Ellipsoid.runFactor`: the determinant factor per step.

## Main results

* `Ellipsoid.run_inv`, `Ellipsoid.run_contains`.
-/

@[expose] public section

namespace Ellipsoid

open Matrix

variable {d : ℕ}

/-- The shrinking ratio `(d/(d + 1))²` of the lower bound of the form per step. -/
noncomputable def lamRatio (d : ℕ) : ℝ := ((d : ℝ) / (d + 1)) ^ 2

/-- One step of the sliding-objective method at the lower bound `lam`: a cut direction `g`
(`−c` at centres of `P`, a separating direction elsewhere), followed by the rounded central cut
with blow-up `μ`, a symmetric entry error at most `ε`, and a centre error `t` with
`‖t‖² ≤ δ² λ*`. -/
def RunStep (P : Set (Fin d → ℝ)) (c : Fin d → ℝ) (μ ε δ lam : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (a : Fin d → ℝ) (A' : Matrix (Fin d) (Fin d) ℝ)
    (a' : Fin d → ℝ) : Prop :=
  ∃ g : Fin d → ℝ, g ≠ 0 ∧ (a ∈ P → g = -c) ∧ (a ∉ P → ∀ x ∈ P, g ⬝ᵥ x ≤ g ⬝ᵥ a) ∧
    ∃ (Δ : Matrix (Fin d) (Fin d) ℝ) (t : Fin d → ℝ), Δᵀ = Δ ∧ (∀ i j, |Δ i j| ≤ ε) ∧
      t ⬝ᵥ t ≤ δ ^ 2 * (lamRatio d * lam) ∧ A' = μ • cutMatrix A g + Δ ∧
      a' = cutCenter A a g + t

/-- The determinant factor of one step of a run of `K` steps from the lower bound `λ₀`. -/
noncomputable def runFactor (d K : ℕ) (μ ε lam₀ : ℝ) : ℝ :=
  μ ^ d * (1 + Real.sqrt d * ε / (μ * (lamRatio d * (lamRatio d ^ K * lam₀)))) ^ d *
    (dil d ^ d * (((d : ℝ) - 1) / ((d : ℝ) + 1)))

/-- The ratio `(d/(d + 1))²` is positive. -/
theorem lamRatio_pos (hd : 2 ≤ d) : 0 < lamRatio d := by
  have := two_le_cast hd
  unfold lamRatio; positivity

/-- The ratio `(d/(d + 1))²` is at most one. -/
theorem lamRatio_le_one : lamRatio d ≤ 1 := by
  unfold lamRatio
  have h0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have : (d : ℝ) / (d + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  exact pow_le_one₀ (by positivity) this

/-- **Invariants of a run.** Along `K` steps, each `A_k` is symmetric, dominates
`λ_k = (d/(d + 1))^{2k} λ₀`, and has `det A_k ≤ F^k det A₀`. -/
theorem run_inv (hd : 2 ≤ d) {P : Set (Fin d → ℝ)} {c : Fin d → ℝ} {μ ε δ lam₀ : ℝ} {K : ℕ}
    (hlam₀ : 0 < lam₀) (hμ : 1 ≤ μ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hround : (1 + δ) ^ 2 ≤ μ - d * ε / (lamRatio d * (lamRatio d ^ K * lam₀)))
    (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (a : ℕ → Fin d → ℝ) (hA₀s : (A 0)ᵀ = A 0)
    (hA₀ : ∀ u, lam₀ * (u ⬝ᵥ u) ≤ form (A 0) u)
    (hstep : ∀ k < K, RunStep P c μ ε δ (lamRatio d ^ k * lam₀) (A k) (a k) (A (k + 1))
      (a (k + 1))) :
    ∀ k ≤ K, (A k)ᵀ = A k ∧ (∀ u, lamRatio d ^ k * lam₀ * (u ⬝ᵥ u) ≤ form (A k) u) ∧
      (A k).det ≤ runFactor d K μ ε lam₀ ^ k * (A 0).det := by
  have hr := lamRatio_pos hd
  have hr1 := lamRatio_le_one (d := d)
  intro k
  induction k with
  | zero => intro _; simpa using ⟨hA₀s, hA₀⟩
  | succ k ih =>
    intro hk
    obtain ⟨hs, hl, hdet⟩ := ih (by omega)
    obtain ⟨g, hg, -, -, Δ, t, hΔs, hΔ, ht, hA', ha'⟩ := hstep k (by omega)
    set lam := lamRatio d ^ k * lam₀
    have hlam : 0 < lam := by positivity
    have hlamK : lamRatio d ^ K * lam₀ ≤ lam := by
      apply mul_le_mul_of_nonneg_right _ hlam₀.le
      exact pow_le_pow_of_le_one hr.le hr1 (by omega)
    have hround' : (1 + δ) ^ 2 ≤ μ - d * ε / (((d : ℝ) / (d + 1)) ^ 2 * lam) := by
      refine hround.trans (sub_le_sub_left ?_ _)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hlamK hr.le
    obtain ⟨-, hs', hl', -, hdet'⟩ :=
      roundStep hd hs hlam hl hg hμ hε hδ hΔs hΔ ht hround' (a := a k)
    rw [← hA'] at hs' hl' hdet'
    refine ⟨hs', fun u => ?_, ?_⟩
    · have := hl' u
      calc lamRatio d ^ (k + 1) * lam₀ * (u ⬝ᵥ u) = ((d : ℝ) / (d + 1)) ^ 2 * lam * (u ⬝ᵥ u) := by
            simp only [lam, lamRatio]; ring
        _ ≤ _ := this
    · have hdetpos : 0 ≤ (A k).det :=
        (posDef_of_form_ge hs hlam hl).det_pos.le
      have hfac : μ ^ d * (1 + Real.sqrt d * ε / (μ * (((d : ℝ) / (d + 1)) ^ 2 * lam))) ^ d *
          (dil d ^ d * (((d : ℝ) - 1) / ((d : ℝ) + 1))) ≤ runFactor d K μ ε lam₀ := by
        unfold runFactor
        have hD := two_le_cast hd
        have hdil := (dil_pos hd).le
        have hq : 0 ≤ ((d : ℝ) - 1) / ((d : ℝ) + 1) := div_nonneg (by linarith) (by linarith)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine pow_le_pow_left₀ (by positivity) ?_ d
        refine (add_le_add_iff_left 1).mpr ?_
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlamK hr.le) (by linarith)
      calc (A (k + 1)).det ≤ μ ^ d * (1 + Real.sqrt d * ε / (μ * (((d : ℝ) / (d + 1)) ^ 2 *
            lam))) ^ d * (dil d ^ d * (((d : ℝ) - 1) / ((d : ℝ) + 1)) * (A k).det) := hdet'
        _ = (μ ^ d * (1 + Real.sqrt d * ε / (μ * (((d : ℝ) / (d + 1)) ^ 2 * lam))) ^ d *
            (dil d ^ d * (((d : ℝ) - 1) / ((d : ℝ) + 1)))) * (A k).det := by ring
        _ ≤ runFactor d K μ ε lam₀ * (A k).det := mul_le_mul_of_nonneg_right hfac hdetpos
        _ ≤ runFactor d K μ ε lam₀ * (runFactor d K μ ε lam₀ ^ k * (A 0).det) := by
            refine mul_le_mul_of_nonneg_left hdet ?_
            unfold runFactor
            have hD := two_le_cast hd
            have hq : 0 ≤ ((d : ℝ) - 1) / ((d : ℝ) + 1) := div_nonneg (by linarith) (by linarith)
            have := (dil_pos hd).le
            positivity
        _ = runFactor d K μ ε lam₀ ^ (k + 1) * (A 0).det := by ring

/-- **The kept set.** If `S ⊆ P` lies in the first ellipsoid and no centre of the run that lies
in `P` beats a point of `S` on `c`, then `S` lies in every ellipsoid of the run. -/
theorem run_contains (hd : 2 ≤ d) {P : Set (Fin d → ℝ)} {c : Fin d → ℝ} {μ ε δ lam₀ : ℝ}
    {K : ℕ} (hlam₀ : 0 < lam₀) (hμ : 1 ≤ μ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hround : (1 + δ) ^ 2 ≤ μ - d * ε / (lamRatio d * (lamRatio d ^ K * lam₀)))
    (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (a : ℕ → Fin d → ℝ) (hA₀s : (A 0)ᵀ = A 0)
    (hA₀ : ∀ u, lam₀ * (u ⬝ᵥ u) ≤ form (A 0) u)
    (hstep : ∀ k < K, RunStep P c μ ε δ (lamRatio d ^ k * lam₀) (A k) (a k) (A (k + 1))
      (a (k + 1)))
    {S : Set (Fin d → ℝ)} (hSP : S ⊆ P) (hS₀ : S ⊆ ellipsoid (A 0) (a 0))
    (hbetter : ∀ k < K, a k ∈ P → ∀ x ∈ S, c ⬝ᵥ a k ≤ c ⬝ᵥ x) :
    ∀ k ≤ K, S ⊆ ellipsoid (A k) (a k) := by
  have hr := lamRatio_pos hd
  have hr1 := lamRatio_le_one (d := d)
  have hinv := run_inv hd hlam₀ hμ hε hδ hround A a hA₀s hA₀ hstep
  intro k
  induction k with
  | zero => intro _; exact hS₀
  | succ k ih =>
    intro hk x hx
    have hxk := ih (by omega) hx
    obtain ⟨hs, hl, -⟩ := hinv k (by omega)
    obtain ⟨g, hg, hin, hout, Δ, t, hΔs, hΔ, ht, hA', ha'⟩ := hstep k (by omega)
    set lam := lamRatio d ^ k * lam₀
    have hlam : 0 < lam := by positivity
    have hlamK : lamRatio d ^ K * lam₀ ≤ lam := by
      apply mul_le_mul_of_nonneg_right _ hlam₀.le
      exact pow_le_pow_of_le_one hr.le hr1 (by omega)
    have hround' : (1 + δ) ^ 2 ≤ μ - d * ε / (((d : ℝ) / (d + 1)) ^ 2 * lam) := by
      refine hround.trans (sub_le_sub_left ?_ _)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hlamK hr.le
    obtain ⟨hmem, -⟩ := roundStep hd hs hlam hl hg hμ hε hδ hΔs hΔ ht hround' (a := a k)
    rw [hA', ha']
    refine hmem x hxk ?_
    by_cases hak : a k ∈ P
    · rw [hin hak, neg_dotProduct, neg_dotProduct, neg_le_neg_iff]
      exact hbetter k (by omega) hak x hx
    · exact hout hak x (hSP hx)

end Ellipsoid
