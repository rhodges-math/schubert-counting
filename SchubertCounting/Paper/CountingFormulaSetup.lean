module

public import SchubertCounting.Paper.CountingAdmissible
public import SchubertCounting.Paper.CountingChartsRecoverMain
public import SchubertCounting.Paper.CountingThirdFlag
public import SchubertCounting.Paper.CountingWeights
public import SchubertCounting.SeriesFields.Main

/-!
# The intersection (2.7) at a valued target, and its points in the charts

Here `a = w₀u`, `a' = w₀v`, `z = w₀w`. Over a field `K`, a flag `F•` is given by a
representative matrix `F` with `F• = F E•`, up to right multiplication by `B⁺` (as in §3).
The target `g` of the paper is the Lean variable `T`; the open Richardson variety `𝓡_{z,a}` is
`InRichardson a z`.
* `IsPairSolution a a' z T F G`: the pair (2.7), `F• ∈ 𝓡_{z,a}`, `G• ∈ 𝓡_{z,a'}`, `F• = g G•`.
* `PairCount a a' z T c`: (2.7) at `g` has exactly `c` solutions, all inside the charts.
* `ChartSolution a a' z T q`: the parameters `q = (x, y)` of the charts give a solution:
  `g Y P_z = X P_z b` with `b ∈ B⁺`, i.e. `F• = X P_z E•`, `G• = Y P_z E•` and `F• = g G•`.
* `card_chartSolution`: under `PairCount`, there are exactly `c` chart solutions, since the
  chart inverse distinguishes the points (`chartMatrix_recover`).
* `IsValuedTarget ω T`: `g` lower triangular over `𝔽 = IterPuiseux N`, with nonzero lower
  entries of values `ν g_e = ω_e`.
* The interfaces consumed by the proof of Theorem 1.5: `GeneralCount` (the general point count
  at a valued target) and `ParamIndependence` (the linear independence over `ℚ` of the values of
  the parameters `q = (x, y)` at every solution).
-/

@[expose] public section

namespace Counting

open SeriesFields Matrix

variable {n : ℕ} {K : Type*} [Field K]

/-- **The pair (2.7)** on representatives `F`, `G` of the flags `F• = F E•`, `G• = G E•`:
`F• ∈ 𝓡_{z,a}`, `G• ∈ 𝓡_{z,a'}` and `F• = g G•` (the target `g` is `T`). -/
def IsPairSolution (a a' z : Equiv.Perm (Fin n)) (T F G : Matrix (Fin n) (Fin n) K) : Prop :=
  InRichardson a z F ∧ InRichardson a' z G ∧ ∃ b, InUpperBorel b ∧ F = T * G * b

/-- Two pairs of representatives give the same pair of flags. -/
def SameFlagPair (p p' : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) : Prop :=
  (∃ b, InUpperBorel b ∧ p'.1 = p.1 * b) ∧ ∃ b, InUpperBorel b ∧ p'.2 = p.2 * b

/-- **(2.7) at `g` has exactly `c` points, all inside the charts**: representatives of `c`
distinct pairs of flags that exhaust the solutions, and every solution is given by the charts
`x ↦ X(x) P_z E•`, `y ↦ Y(y) P_z E•` at nonzero parameters. -/
def PairCount (a a' z : Equiv.Perm (Fin n)) (T : Matrix (Fin n) (Fin n) K) (c : ℕ) : Prop :=
  (∃ sol : Fin c → Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K,
    (∀ i, IsPairSolution a a' z T (sol i).1 (sol i).2) ∧
    (∀ i j, SameFlagPair (sol i) (sol j) → i = j) ∧
    ∀ F G, IsPairSolution a a' z T F G → ∃ i, SameFlagPair (sol i) (F, G)) ∧
  ∀ F G, IsPairSolution a a' z T F G → ∃ x y : ℕ → K, (∀ j, x j ≠ 0) ∧ (∀ j, y j ≠ 0) ∧
    SameFlagPair (chartMatrix a z x, chartMatrix a' z y) (F, G)

/-- **A chart solution**: nonzero parameters `q = (x, y)` with `g Y(y) P_z = X(x) P_z b`,
`b ∈ B⁺`, i.e. `F• = X P_z E•` and `G• = Y P_z E•` satisfy (2.7). -/
def ChartSolution (a a' z : Equiv.Perm (Fin n)) (T : Matrix (Fin n) (Fin n) K)
    (q : Fin (numParams a a' z) → K) : Prop :=
  (∀ i, q i ≠ 0) ∧ ∃ b, InUpperBorel b ∧
    T * chartMatrix a' z (yPart (paramCount a z) q) =
      chartMatrix a z (xPart (paramCount a z) q) * b

/-- The parameters of a chart solution are units. -/
theorem isUnit_xPart {dx d : ℕ} {q : Fin d → K} (hq : ∀ i, q i ≠ 0) (j : ℕ) :
    IsUnit (xPart dx q j) := by
  unfold xPart; split_ifs
  · exact isUnit_iff_ne_zero.2 (hq _)
  · exact isUnit_one

/-- The parameters of a chart solution are units. -/
theorem isUnit_yPart {dx d : ℕ} {q : Fin d → K} (hq : ∀ i, q i ≠ 0) (j : ℕ) :
    IsUnit (yPart dx q j) := by
  unfold yPart; split_ifs
  · exact isUnit_iff_ne_zero.2 (hq _)
  · exact isUnit_one

/-- A parameter list is determined by its two parts. -/
theorem eq_of_parts {dx d : ℕ} {q q' : Fin d → K}
    (hx : ∀ j, j < dx → xPart dx q j = xPart dx q' j)
    (hy : ∀ j, dx + j < d → yPart dx q j = yPart dx q' j) : q = q' := by
  funext i
  by_cases hi : i.val < dx
  · have := hx i.val hi
    simpa [xPart, i.isLt, hi] using this
  · have h1 : dx + (i.val - dx) < d := by omega
    have := hy (i.val - dx) h1
    simp only [yPart, h1, ↓reduceDIte] at this
    convert this using 2 <;> exact Fin.ext (by simp only; omega)

/-- **The chart inverse distinguishes points** (`chartMatrix_recover`): if
`X(x') P_z E• = X(x) P_z E•` as flags, the parameters of the omissions agree. -/
theorem chart_params_eq {a z : Equiv.Perm (Fin n)}
    (hz : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a) {x x' : ℕ → K}
    (hx : ∀ i, IsUnit (x i)) (hx' : ∀ i, IsUnit (x' i)) {c : Matrix (Fin n) (Fin n) K}
    (hc : InUpperBorel c) (h : chartMatrix a z x' = chartMatrix a z x * c) (j : ℕ)
    (hj : j < paramCount a z) : x' j = x j := by
  obtain ⟨O₁, O₂, hO⟩ := chartMatrix_recover (Q := K) hz j hj
  rw [(hO x' hx' 1 inUpperBorel_one).2, Matrix.mul_one, h, (hO x hx c hc).2]

/-- The chart parameters give a solution of (2.7). -/
theorem isPairSolution_of_chartSolution {a a' z : Equiv.Perm (Fin n)}
    (hz : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a')
    {T : Matrix (Fin n) (Fin n) K} {q : Fin (numParams a a' z) → K}
    (hq : ChartSolution a a' z T q) :
    IsPairSolution a a' z T (chartMatrix a z (xPart (paramCount a z) q))
      (chartMatrix a' z (yPart (paramCount a z) q)) := by
  obtain ⟨hq0, b, hb, hTb⟩ := hq
  obtain ⟨b', hb', h1, h2⟩ := hb.exists_inv
  refine ⟨inRichardson_chartMatrix hz (isUnit_xPart hq0), inRichardson_chartMatrix hz'
    (isUnit_yPart hq0), b', hb', ?_⟩
  rw [hTb, Matrix.mul_assoc, h2, Matrix.mul_one]

/-- Equal flags in the same chart have equal parameters. -/
theorem params_eq_of_sameFlag {a z : Equiv.Perm (Fin n)}
    (hz : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a) {x x' : ℕ → K}
    (hx : ∀ i, IsUnit (x i)) (hx' : ∀ i, IsUnit (x' i)) {R b b' : Matrix (Fin n) (Fin n) K}
    (hb : InUpperBorel b) (hb' : InUpperBorel b') (h : chartMatrix a z x = R * b)
    (h' : chartMatrix a z x' = R * b') (j : ℕ) (hj : j < paramCount a z) : x' j = x j := by
  obtain ⟨bi, hbi, h1, h2⟩ := hb.exists_inv
  refine chart_params_eq hz hx hx' (hbi.mul hb') ?_ j hj
  rw [h', h, Matrix.mul_assoc, ← Matrix.mul_assoc b, h2, Matrix.one_mul]

/-- **Counting in the charts**: when (2.7) at `g` has exactly `c` points, all inside the charts,
there are exactly `c` chart solutions; the chart inverse distinguishes them. -/
theorem card_chartSolution {a a' z : Equiv.Perm (Fin n)}
    (hz : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a')
    {T : Matrix (Fin n) (Fin n) K} {c : ℕ} (hc : PairCount a a' z T c) :
    Nat.card {q // ChartSolution a a' z T q} = c := by
  obtain ⟨⟨sol, hsol, hdist, hall⟩, hcharts⟩ := hc
  have hΦ : ∀ q : {q // ChartSolution a a' z T q}, ∃ i, SameFlagPair (sol i)
      (chartMatrix a z (xPart (paramCount a z) q.1),
        chartMatrix a' z (yPart (paramCount a z) q.1)) :=
    fun q => hall _ _ (isPairSolution_of_chartSolution hz hz' q.2)
  choose Φ hΦ using hΦ
  rw [← Nat.card_fin c]
  refine Nat.card_congr (Equiv.ofBijective Φ ⟨fun q q' hqq => ?_, fun i => ?_⟩)
  · obtain ⟨⟨b₁, hb₁, e₁⟩, ⟨b₂, hb₂, e₂⟩⟩ := hΦ q
    obtain ⟨⟨b₁', hb₁', e₁'⟩, ⟨b₂', hb₂', e₂'⟩⟩ := hΦ q'
    rw [hqq] at e₁ e₂
    refine Subtype.ext (eq_of_parts (dx := paramCount a z) (fun j hj => ?_) fun j hj => ?_)
    · exact (params_eq_of_sameFlag hz (isUnit_xPart q'.2.1) (isUnit_xPart q.2.1) hb₁' hb₁ e₁'
        e₁ j hj)
    · exact (params_eq_of_sameFlag hz' (isUnit_yPart q'.2.1) (isUnit_yPart q.2.1) hb₂' hb₂ e₂'
        e₂ j (by unfold numParams at hj; omega))
  · obtain ⟨x, y, hx, hy, ⟨b₁, hb₁, e₁⟩, ⟨b₂, hb₂, e₂⟩⟩ := hcharts _ _ (hsol i)
    simp only at e₁ e₂
    obtain ⟨-, -, b₀, hb₀, e₀⟩ := hsol i
    set dx := paramCount a z
    let q : Fin (numParams a a' z) → K := fun k => if k.val < dx then x k.val else y (k.val - dx)
    have hqx : chartMatrix a z (xPart dx q) = chartMatrix a z x := by
      rw [chartMatrix_eq hz, chartMatrix_eq hz, shearX_congr a z (q := xPart dx q) (q' := x)
        fun j hj => ?_]
      have : j < numParams a a' z := by unfold numParams; omega
      have hj' : j < dx := hj
      simp only [xPart, q, this, hj', and_self, ↓reduceDIte, ↓reduceIte]
    have hqy : chartMatrix a' z (yPart dx q) = chartMatrix a' z y := by
      rw [chartMatrix_eq hz', chartMatrix_eq hz', shearX_congr a' z (q := yPart dx q) (q' := y)
        fun j hj => ?_]
      have : dx + j < numParams a a' z := by unfold numParams; omega
      simp only [yPart, q, this, ↓reduceDIte, show ¬ (dx + j < dx) by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
    have hq0 : ∀ k, q k ≠ 0 := fun k => by
      simp only [q]; split_ifs
      · exact hx _
      · exact hy _
    obtain ⟨b₀', hb₀', -, h₀⟩ := hb₀.exists_inv
    obtain ⟨b₂', hb₂', -, h₂⟩ := hb₂.exists_inv
    have hsolq : ChartSolution a a' z T q := by
      refine ⟨hq0, b₁ * b₀' * b₂', (hb₁.mul hb₀').mul hb₂', ?_⟩
      rw [hqx, hqy]
      symm
      calc chartMatrix a z x * (b₁ * b₀' * b₂') = chartMatrix a z x * b₁ * b₀' * b₂' := by
            simp only [Matrix.mul_assoc]
        _ = T * (sol i).2 * (b₀ * b₀') * b₂' := by rw [← e₁, e₀]; simp only [Matrix.mul_assoc]
        _ = T * chartMatrix a' z y * (b₂ * b₂') := by
            rw [h₀, Matrix.mul_one, e₂]; simp only [Matrix.mul_assoc]
        _ = T * chartMatrix a' z y := by rw [h₂, Matrix.mul_one]
    refine ⟨⟨q, hsolq⟩, hdist _ _ ?_⟩
    obtain ⟨⟨c₁, hc₁, f₁⟩, ⟨c₂, hc₂, f₂⟩⟩ := hΦ ⟨q, hsolq⟩
    simp only [hqx, hqy] at f₁ f₂
    exact ⟨⟨c₁ * b₁, hc₁.mul hb₁, by rw [e₁, f₁, Matrix.mul_assoc]⟩,
      ⟨c₂ * b₂, hc₂.mul hb₂, by rw [e₂, f₂, Matrix.mul_assoc]⟩⟩

/-- **A valued target** (proof of Theorem 1.5): `g` is lower triangular over
`𝔽 = IterPuiseux N`, and its lower entries are nonzero with values `ν g_e = ω_e`. -/
def IsValuedTarget {b : ℕ} (ω : LowerPos n → Fin b → ℚ)
    (T : Matrix (Fin n) (Fin n) (IterPuiseux b)) : Prop :=
  (∀ r c : Fin n, r < c → T r c = 0) ∧
    ∀ e : LowerPos n, T e.row e.col ≠ 0 ∧ IterPuiseux.valVec b (T e.row e.col) = ω e

/-- **Consumed interface: the general point count at a valued target.** For values `ω`
that are linearly independent over `ℚ` and strictly Monge (2.46), and every valued target `g`,
the intersection (2.7) at `g` has exactly `c = c^w_{u,v}` points, all inside the charts. -/
def GeneralCount (a a' z : Equiv.Perm (Fin n)) (c : ℕ) : Prop :=
  ∀ ω : LowerPos n → Fin (numLower n) → ℚ, LinearIndependent ℚ ω → IsStrictMonge ω →
    ∀ T, IsValuedTarget ω T → PairCount a a' z T c

/-- **Consumed interface: independence of the parameter values** for the shear parameters: at every
chart solution at a
valued target with independent strictly Monge values, the values of the `ℓ(w)` parameters
`q = (x, y)` (entries of the list `Q = (y^rev, τ, ζ^rev, x)`) are linearly independent over `ℚ`. -/
def ParamIndependence (a a' z : Equiv.Perm (Fin n)) : Prop :=
  ∀ ω : LowerPos n → Fin (numLower n) → ℚ, LinearIndependent ℚ ω → IsStrictMonge ω →
    ∀ T, IsValuedTarget ω T → ∀ q, ChartSolution a a' z T q →
      LinearIndependent ℚ fun i => IterPuiseux.valVec (numLower n) (q i)

end Counting
