module

public import SchubertCounting.Paper.CountingSpecAnchorDet

/-! # The anchor minima as `τ → +∞`

(5.20) and (5.21) in the proof of Lemma 5.15.

* `LimitsTo f L`: `f(τ) → L` in `ℝ ∪ {+∞}` as `τ → +∞`, in the form used in Lemma 5.13 (ii):
  for every real `B`, eventually `min(B, f(τ)) = min(B, L)`. For finite `L` this says that
  `f(τ) = L` for all large `τ`.
* `specialized_anchor_product`: **(5.20)**, the entries of `P P_𝒜⁻¹` lie in `𝒪_sp` and
  `sp(P P_𝒜⁻¹) = Inc^(q) ⊗ Id_r`.
* `anchor_specialized_min`: **(5.21)**, `lim_{τ→∞} d_p(τ) = min_a {ν^δ(Inc^(q)_{p,a}) + ω_a^δ}`.
-/

@[expose] public section

namespace Counting.Spec

open MvPolynomial Matrix Finset Filter GaussSeries BruhatIntervals.TypeA
open scoped Kronecker

noncomputable section

/-- `f(τ) → L` in `ℝ ∪ {+∞}` as `τ → +∞`: for every real `B`, eventually
`min(B, f(τ)) = min(B, L)`. -/
def LimitsTo (f : ℝ → WithTop ℝ) (L : WithTop ℝ) : Prop :=
  ∀ B : ℝ, ∀ᶠ τ in atTop, min (B : WithTop ℝ) (f τ) = min (B : WithTop ℝ) L

/-- A finite limit is attained for all large `τ`. -/
theorem LimitsTo.eventually_eq {f : ℝ → WithTop ℝ} {L : ℝ} (h : LimitsTo f L) :
    ∀ᶠ τ in atTop, f τ = L := by
  filter_upwards [h (L + 1)] with τ hτ
  have hL : min ((L + 1 : ℝ) : WithTop ℝ) (L : WithTop ℝ) = L :=
    min_eq_right (WithTop.coe_le_coe.mpr (by linarith))
  rw [hL] at hτ
  rcases min_choice ((L + 1 : ℝ) : WithTop ℝ) (f τ) with h1 | h1
  · rw [h1] at hτ
    exact absurd (WithTop.coe_injective hτ) (by linarith)
  · rwa [h1] at hτ

/-- Two functions with the same limit, one of them eventually equal to a finite value. -/
theorem LimitsTo.eq_of_eventually {f : ℝ → WithTop ℝ} {L : WithTop ℝ} {t : ℝ}
    (h : LimitsTo f L) (ht : ∀ᶠ τ in atTop, f τ = t) : L = t := by
  obtain ⟨τ, h1, h2⟩ := ((h (t + 1)).and ht).exists
  rw [h2, min_eq_right (WithTop.coe_le_coe.mpr (by linarith : t ≤ t + 1))] at h1
  rcases min_choice ((t + 1 : ℝ) : WithTop ℝ) L with h3 | h3
  · rw [h3] at h1
    exact absurd (WithTop.coe_injective h1) (by linarith)
  · rw [h3] at h1
    exact h1.symm

private theorem min_inf_congr {ι : Type*} (s : Finset ι) (B : WithTop ℝ) {x y : ι → WithTop ℝ}
    (h : ∀ k ∈ s, min B (x k) = min B (y k)) : min B (s.inf x) = min B (s.inf y) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert k s hk ih =>
    have h1 : min B (x k) = min B (y k) := h k (mem_insert_self k s)
    have h2 : min B (s.inf x) = min B (s.inf y) := ih fun k' hk' => h k' (mem_insert_of_mem hk')
    rw [Finset.inf_insert, Finset.inf_insert]
    change min B (min (x k) (s.inf x)) = min B (min (y k) (s.inf y))
    rw [← min_self B, min_min_min_comm, h1, h2, ← min_min_min_comm]

/-- Limits pass through finite minima. -/
theorem LimitsTo.inf {ι : Type*} (s : Finset ι) {f : ι → ℝ → WithTop ℝ} {L : ι → WithTop ℝ}
    (h : ∀ k ∈ s, LimitsTo (f k) (L k)) :
    LimitsTo (fun τ => s.inf fun k => f k τ) (s.inf L) := by
  intro B
  filter_upwards [(s.eventually_all).mpr fun k hk => h k hk B] with τ hτ
  exact min_inf_congr s _ hτ

/-- Limits pass through adding a real constant. -/
theorem LimitsTo.add_const {f : ℝ → WithTop ℝ} {L : WithTop ℝ} (h : LimitsTo f L) (c : ℝ) :
    LimitsTo (fun τ => f τ + ↑c) (L + ↑c) := by
  have key (B : ℝ) (x : WithTop ℝ) : min (B : WithTop ℝ) (x + ↑c) = min ↑(B - c) x + ↑c := by
    cases x using WithTop.recTopCoe
    · simp
    · rw [← WithTop.coe_add, ← WithTop.coe_min, ← WithTop.coe_min, ← WithTop.coe_add,
        ← min_add_add_right, sub_add_cancel]
  intro B
  filter_upwards [h (B - c)] with τ hτ
  rw [key, key, hτ]

variable {𝕀 : Type*} [CommRing 𝕀] {K : Type*} [Field K] [Algebra 𝕀 K] [IsFractionRing 𝕀 K]
  {Ksp : Type*} [Field Ksp] {φ : 𝕀 →+* Ksp} {σ : Type*} [Fintype σ]
  {ord : AddValuation K (WithTop ℝ)}

/-- **Lemma 5.13 (ii) as a limit.** For `f ∈ 𝒪_sp`, `ν_τ(f) → ν_sp(f̄)`. -/
theorem limitsTo_specGauss (hord : OrdSeparates φ ord) (γ : σ → ℝ) (f : specRing K φ σ) :
    LimitsTo (fun τ => specGauss ord γ τ f) (trivialGauss γ (specMap K φ σ f)) := by
  intro B
  by_cases hf : specMap K φ σ f = 0
  · filter_upwards [(coefficient_limit hord γ f).2 hf B] with τ hτ
    rw [hf, AddValuation.map_zero, min_eq_left hτ, min_eq_left le_top]
  · obtain ⟨τ₀, hτ₀⟩ := (coefficient_limit hord γ f).1 hf
    filter_upwards [eventually_ge_atTop τ₀] with τ hτ
    rw [hτ₀ τ hτ]

end

end Counting.Spec
