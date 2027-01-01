module

public import SchubertCounting.Paper.CountingPerturbCenterChart
public import SchubertCounting.Paper.CountingPerturbCenterFamily

/-! # The ordered bound (statement)

For every consistent label and all `ℓ, h ≥ 1`, the linear map from the `B_j` to the `g_e/μ_e`
in the response `g_e = ∑_j t_j Φ_{ej}(ξ, η)[B_j]` has integral Taylor coefficients.

The variations are the variables of `MvPowerSeries (ChartVar a a' z ℓ h) 𝔽`: `xiVar` (the
entries of the `ξ_k`) and `etaVar` (the entries of the `η_k`). At a center `(q, t)` (`IsCenter`,
any point with the prescribed values) the linear map `B_j ↦ g_e / g_e(0)` has matrix
`t_j Φ_{ej} / g_e(0)`, with `Φ = respMap` of the varied charts (`CountingPerturbCenterResponse`).
Dividing by `g_e(0)` instead of `μ_e` changes nothing: both have the value `ν μ_e`
(`centerTarget_valued`). `OrderedBound a a' z` is the ordered bound for every independent strictly
Monge choice of values.
-/

@[expose] public section

namespace Counting

open MvPowerSeries SeriesFields IterPuiseux

variable {n : ℕ}

variable (a a' z : Equiv.Perm (Fin n))

/-- The variables of the chart variations: entries of the `ξ_k` (`ℓ × ℓ`, one for each
parameter `x_k`) and of the `η_k` (`h × h`, one for each parameter `y_k`). -/
abbrev ChartVar (ℓ h : ℕ) : Type :=
  (Fin (paramCount a z) × Fin ℓ × Fin ℓ) ⊕ (Fin (paramCount a' z) × Fin h × Fin h)

/-- The first list of variations `ξ_k`, as matrices of variables (`0` beyond the list). -/
noncomputable def xiVar (ℓ h : ℕ) (K : Type*) [Field K] :
    ℕ → Matrix (Fin ℓ) (Fin ℓ) (MvPowerSeries (ChartVar a a' z ℓ h) K) :=
  fun k i j => if hk : k < paramCount a z then X (Sum.inl (⟨k, hk⟩, i, j)) else 0

/-- The second list of variations `η_k`, as matrices of variables (`0` beyond the list). -/
noncomputable def etaVar (ℓ h : ℕ) (K : Type*) [Field K] :
    ℕ → Matrix (Fin h) (Fin h) (MvPowerSeries (ChartVar a a' z ℓ h) K) :=
  fun k i j => if hk : k < paramCount a' z then X (Sum.inr (⟨k, hk⟩, i, j)) else 0

variable {a a' z}

end Counting
