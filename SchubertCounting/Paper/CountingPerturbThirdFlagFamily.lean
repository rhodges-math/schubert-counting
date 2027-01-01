module

public import SchubertCounting.Paper.CountingPerturbThirdFlagChart

/-! # The bound on the prefix fractions for the family `g(b)`

Along the family `g(b) = ∑_j L_j ⊗ (I_h + b_j)` with fixed first flag `X = X(x)`,
the third flag has representative `𝓗(b) = U(g(b))⁻¹ (X ⊗ I_h)` and parameters
`ζ_j(b) = O₁(𝓗)⁻¹ O₂(𝓗)` for the chart of `(a, w₀ a')` (`zetaFam`); at the center they are the
scalars `ζ_j(0)` (`zetaCenter`). **The bound for `ζ`** (`zetaFam_rel_mem`): if all the prefix
fractions `f_{ℓ,I}` have integral Taylor coefficients, then so do all relative blocks of the
third chart, for a center lying on the third chart.
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux Matrix MvPowerSeries BruhatIntervals BruhatIntervals.TypeA

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)} {h : ℕ}

/-- The representative `X(x)` of the first flag at the parameters `q = (x, y)`. -/
noncomputable def firstRep {K : Type*} [Field K] (a a' z : Equiv.Perm (Fin n))
    (q : Fin (numParams a a' z) → K) : Matrix (Fin n) (Fin n) K :=
  chartMatrix a z (xPart (paramCount a z) q)

variable (a a' z h) in
/-- **The blocks `ζ_j(b)` of the third chart along the family `g(b)`.** -/
noncomputable def zetaFam (L : Label n (numParams a a' z))
    (q : Fin (numParams a a' z) → IterPuiseux b) (t : AllowedPos z → IterPuiseux b) (j : ℕ) :
    Matrix (Fin h) (Fin h) (MvPowerSeries (AllowedPos z × Fin h × Fin h) (IterPuiseux b)) :=
  thirdParam a (Fin.revPerm * a') (IterPuiseux b) j (famTarget a a' z h L q t)
    ((firstRep a a' z q).map scalarBlk)

variable (a a' z) in
/-- **The scalars `ζ_j(0)` of the third chart at the center.** -/
noncomputable def zetaCenter (L : Label n (numParams a a' z))
    (q : Fin (numParams a a' z) → IterPuiseux b) (t : AllowedPos z → IterPuiseux b) (j : ℕ) :
    IterPuiseux b :=
  thirdParam a (Fin.revPerm * a') (IterPuiseux b) j (centerTarget a a' z L q t) (firstRep a a' z q)

variable {ω : LowerPos n → Fin b → ℚ} {L : Label n (numParams a a' z)}
  {q : Fin (numParams a a' z) → IterPuiseux b} {t : AllowedPos z → IterPuiseux b}

/-- **The bound for `ζ` along the family `g(b)`**: at a center of a consistent label lying on
the third chart, if all prefix fractions `f_{ℓ,I}` have integral Taylor coefficients, then all
Taylor coefficients of every relative block `ζ_j(b) / ζ_j(0)` are integral. -/
theorem zetaFam_rel_mem (hL : L.IsLabel z) (hω : LinearIndependent ℚ ω) (hM : IsStrictMonge ω)
    (hC : IsConsistent a a' z ω L) (hc : IsCenter ω L q t) [NeZero h]
    (hpre : ∀ ℓ (hℓ : ℓ ≤ n) (I : Fin ℓ → Fin n),
      constantCoeff (prefixDet (reprH (famTarget a a' z h L q t)
        ((firstRep a a' z q).map scalarBlk)) hℓ I) ≠ 0 →
      C (constantCoeff (prefixDet (reprH (famTarget a a' z h L q t)
        ((firstRep a a' z q).map scalarBlk)) hℓ I))⁻¹ *
        prefixDet (reprH (famTarget a a' z h L q t) ((firstRep a a' z q).map scalarBlk)) hℓ I ∈
          intSeries (val b) (AllowedPos z × Fin h × Fin h))
    (hz : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a) (j : ℕ)
    (hj : j < paramCount a (Fin.revPerm * a'))
    (hthird : ∃ (ζc : ℕ → IterPuiseux b) (c₀ : Matrix (Fin n) (Fin n) (IterPuiseux b)),
      (∀ k, IsUnit (ζc k)) ∧ InUpperBorel c₀ ∧
        reprH (centerTarget a a' z L q t) (firstRep a a' z q) =
          chartMatrix a (Fin.revPerm * a') ζc * c₀)
    (x y : Fin h) (m : AllowedPos z × Fin h × Fin h →₀ ℕ) :
    0 ≤ val b (MvPowerSeries.coeff m
      (C (zetaCenter a a' z L q t j)⁻¹ * (zetaFam a a' z h L q t j) x y)) := by
  rw [famTarget_eq_pertTarget_center hL hω hC hc] at hpre
  have := thirdParam_rel_mem (complexResidue_val b) (isMongeTarget_center hL hω hM hC hc)
    (famPoly_gaussVal_nonneg hL hω hC hc) (famPoly_const hL hω hC hc)
    (famPoly_conj a a' z h L q t) (firstRep a a' z q) hpre hz j hj hthird x y
  rw [zetaFam, famTarget_eq_pertTarget_center hL hω hC hc]
  exact this m

end Counting
