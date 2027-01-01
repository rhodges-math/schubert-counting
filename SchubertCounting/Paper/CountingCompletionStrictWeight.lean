module

public import SchubertCounting.Paper.CountingCompletionStrictPair
public import SchubertCounting.Paper.CountingCompletionStrictField
public import SchubertCounting.Paper.CountingCompletionStrictPhiEval
public import SchubertCounting.Paper.CountingDigitsStrictUnique

/-!
# The strictly normalized basis of the least pair is defined over `𝔻`

Let `W` be either lattice of the least maximizing pair and `L° D_0` its strictly normalized basis.
For a finite extension `K` carrying a minimizing substitution and `λ ∈ K^×`, the substitution `σ_λ`
fixes the extension of `W`, so by uniqueness of strictly normalized bases it fixes the extension of
`L°` (`substL_strict_fixed`). Comparing coefficients at the word `w` and the exponent `t`:
`λ^{ρ_a(w) - t} = 1` for all `λ ∈ K^×`; taking `|K|` large, every term `c_w w π^t` of `L°_{ij}` has
`ρ_a(w) = t` (`strict_coeff_weight`). Then `L°_{ij} = ∑_t π^t f_t` with `f_t ∈ 𝔻` homogeneous of
weight `t`, which is the image under `φ_a` of `∑_t f_t`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {k : Type} [Field k] {r s : ℕ} {F : Type} [Fintype F] (P : OptData k r s F)

namespace OptData

variable {P}

omit [Fintype F] in
/-- The maximum value `d` of `vol R - vol V` is unique. -/
theorem IsMaxValue.eq {d d' : ℤ} (h : P.IsMaxValue d) (h' : P.IsMaxValue d') : d = d' := by
  have key : ∀ {d d' : ℤ}, P.IsMaxValue d → P.IsMaxValue d' → d ≤ d' := by
    rintro d d' h h'
    obtain ⟨V, R, hF, vV, vR, hV, hR, rfl⟩ := h.2
    exact h'.1 V R vV vR hF hV hR
  exact le_antisymm (key h h') (key h' h)

omit [Fintype F] in
/-- The least maximizing pair is unique. -/
theorem IsLeastMaxPair.eq {d : ℤ} {Vs Rs Vs' Rs' : Set (Fin s → Laur (SkewD k r))}
    (h : P.IsLeastMaxPair d Vs Rs) (h' : P.IsLeastMaxPair d Vs' Rs') : Vs = Vs' ∧ Rs = Rs' := by
  obtain ⟨a1, a2⟩ := h.2.2 Vs' Rs' h'.1 h'.2.1
  obtain ⟨b1, b2⟩ := h'.2.2 Vs Rs h.1 h.2.1
  exact ⟨subset_antisymm a1 b1, subset_antisymm a2 b2⟩

end OptData

/-- **`σ_λ` fixes the extended strictly normalized basis** of either lattice of the least pair. -/
theorem substL_strict_fixed {d : ℤ} {Vs Rs W : Set (Fin s → Laur (SkewD k r))}
    (hLP : P.LeastPairAt d Vs Rs) (hW : W = Vs ∨ W = Rs)
    {Lc : Matrix (Fin s) (Fin s) (Laur (SkewD k r))} {dd : Fin s → ℤ} (hB : IsStrictBasis W Lc dd)
    {h : ℕ} (hh : 0 < h) (K : Type) [Field K] [Algebra k K] [FiniteDimensional k K]
    (Y : F → Matrix (Fin h) (Fin h) K) (hY : IsOrdDet (P.secondPencil K Y) (h * d)) (lam : Kˣ) :
    (Lc.map (extendL (k := k) K r)).map (substL P.a lam) = Lc.map (extendL (k := k) K r) := by
  have hfix : vecMap (substL P.a lam) '' extendSet K W = extendSet K W := by
    obtain ⟨hR, hV⟩ := substL_extendSet P lam hLP hh Y hY
    rcases hW with rfl | rfl
    exacts [hV, hR]
  have h1 := (hB.extendL (K := K)).substL P.a lam
  rw [hfix] at h1
  exact (h1.unique (hB.extendL (K := K))).2

/-- The coefficient at `w π^t` of `σ_λ(x)` for `x` defined over `𝕜`. -/
theorem coeff_substL_extend {K : Type} [Field K] [Algebra k K] (a : Fin r → ℤ) (lam : Kˣ)
    (x : Laur (SkewD k r)) (t : ℤ) (g : CostGroup (Fin r) 0) :
    ((coeffL (substL a lam (extendL K r x)) t : SkewD K r) : SeriesField K (Fin r) 0).coeff g =
      ((lam⁻¹ ^ t : Kˣ) : K) * (((lam ^ rho a (CostGroup.toFreeGroup g) : Kˣ) : K) *
        algebraMap k K (((coeffL x t : SkewD k r) : SeriesField k (Fin r) 0).coeff g)) := by
  rw [coeffL_substL]
  change (algebraMap K (SeriesField K (Fin r) 0) ((lam⁻¹ ^ t : Kˣ) : K) *
    wtTwist a lam (extendD K r (coeffL x t) : SeriesField K (Fin r) 0)).coeff g = _
  rw [MNSeries.algebraMap_apply, MNSeries.coeff_single_mul, inv_one, one_mul, coeff_wtTwist]
  rfl

/-- The coefficient at `w π^t` of the extension of `x`. -/
theorem coeff_extendL {K : Type} [Field K] [Algebra k K] (x : Laur (SkewD k r)) (t : ℤ)
    (g : CostGroup (Fin r) 0) :
    ((coeffL (extendL K r x) t : SkewD K r) : SeriesField K (Fin r) 0).coeff g =
      algebraMap k K (((coeffL x t : SkewD k r) : SeriesField k (Fin r) 0).coeff g) :=
  rfl

variable [Fintype k]

/-- **Every term `c_w w π^t` of `L°_{ij}` has weight `ρ_a(w) = t`.** -/
theorem strict_coeff_weight {d : ℤ} {Vs Rs W : Set (Fin s → Laur (SkewD k r))}
    (hLP : P.LeastPairAt d Vs Rs) (hW : W = Vs ∨ W = Rs)
    {Lc : Matrix (Fin s) (Fin s) (Laur (SkewD k r))} {dd : Fin s → ℤ} (hB : IsStrictBasis W Lc dd)
    {h : ℕ} (hh : 0 < h) (K₀ : Type) [Field K₀] [Algebra k K₀] [FiniteDimensional k K₀]
    (Y₀ : F → Matrix (Fin h) (Fin h) K₀) (hY₀ : IsOrdDet (P.secondPencil K₀ Y₀) (h * d))
    (i j : Fin s) (t : ℤ) (g : CostGroup (Fin r) 0)
    (hc : ((coeffL (Lc i j) t : SkewD k r) : SeriesField k (Fin r) 0).coeff g ≠ 0) :
    rho P.a (CostGroup.toFreeGroup g) = t := by
  set n := rho P.a (CostGroup.toFreeGroup g) - t
  obtain ⟨K, _, _, _, _, Y, hN, hY⟩ := exists_large_minimizer P K₀ Y₀ hY₀ (n.natAbs + 1)
  have key : ∀ lam : Kˣ, lam ^ n = 1 := by
    intro lam
    have e := congrArg (fun y => ((coeffL y t : SkewD K r) : SeriesField K (Fin r) 0).coeff g)
      (congrFun (congrFun (substL_strict_fixed P hLP hW hB hh K Y hY lam) i) j)
    simp only [Matrix.map_apply] at e
    rw [coeff_substL_extend, coeff_extendL, ← mul_assoc] at e
    have hc' : algebraMap k K (((coeffL (Lc i j) t : SkewD k r) :
        SeriesField k (Fin r) 0).coeff g) ≠ 0 := (map_ne_zero _).mpr hc
    have e2 : ((lam⁻¹ ^ t : Kˣ) : K) * ((lam ^ rho P.a (CostGroup.toFreeGroup g) : Kˣ) : K) = 1 :=
      mul_right_cancel₀ hc' (e.trans (one_mul _).symm)
    refine Units.ext ?_
    rw [Units.val_one, ← e2, ← Units.val_mul, _root_.zpow_sub, _root_.inv_zpow, mul_comm]
  have := eq_zero_of_zpow_eq_one hN key
  omega

end Counting
