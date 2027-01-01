module

public import SchubertCounting.Paper.CountingUniSquareData

/-! # The size of the tuple of Construction 7.36 (Lemma 7.37)

With `m₀` letters, size bound `s ≥ 1` and `q = |K|`: `b_r ≤ 2 s e = 4 m₀² s²`,
`b_γ = (m₀ + 1) b_r + b_c ≤ 12 m₀³ s²`, hence `b_γ² + 2 ≤ 2^{18 + 6 log₂ m₀ + 4 log₂ s}`; the degree
`[F : K] ≤ 2 ⌈log_q (b_γ² + 2)⌉ + 1` of the shortest quadratic tower is therefore at most
`37 (1 + log₂ m₀ + log₂ s)`, and `h_* = b_r d_z [F : K] ≤ 2 s b_r² [F : K]` gives

  `h_* ≤ 1184 m₀⁴ s⁵ (1 + log₂ m₀ + log₂ s) = O(m₀⁴ s⁵ (1 + log m₀ + log s))`

(`uniSize_log_bound`, `UniSquareData.size_le_log`; `log₂` is `Nat.log 2`).
-/

@[expose] public section

namespace Counting

open Module

private theorem uniStretch_le (s m : ℕ) : foldedStretchLimit s m ≤ (m + 2) * foldedCycle s m := by
  unfold foldedStretchLimit foldedInputCount
  have := Nat.sub_le (foldedCycle s m) (foldedGap s m)
  nlinarith

/-- `b_γ ≤ 12 m₀³ s²`. -/
theorem uniStretch_le_cube {s m : ℕ} (hs : 0 < s) (hm : 0 < m) :
    foldedStretchLimit s m ≤ 12 * m ^ 3 * s ^ 2 := by
  have hc := foldedCycle_le hs hm
  unfold foldedGap at hc
  calc foldedStretchLimit s m ≤ (m + 2) * foldedCycle s m := uniStretch_le s m
    _ ≤ (3 * m) * (2 * (s * (2 * m * m * s))) := Nat.mul_le_mul (by omega) hc
    _ = 12 * m ^ 3 * s ^ 2 := by ring

/-- `b_γ² + 2 ≤ 2^{18 + 6 log₂ m₀ + 4 log₂ s}`. -/
theorem uniStretch_sq_le {s m : ℕ} (hs : 0 < s) (hm : 0 < m) :
    foldedStretchLimit s m ^ 2 + 2 ≤ 2 ^ (18 + 6 * Nat.log 2 m + 4 * Nat.log 2 s) := by
  set P := 2 ^ Nat.log 2 m with hPdef
  set Q := 2 ^ Nat.log 2 s with hQdef
  have hm2 : m < 2 ^ (Nat.log 2 m).succ := Nat.lt_pow_succ_log_self (by decide) m
  have hs2 : s < 2 ^ (Nat.log 2 s).succ := Nat.lt_pow_succ_log_self (by decide) s
  rw [pow_succ, ← hPdef] at hm2
  rw [pow_succ, ← hQdef] at hs2
  have hP : 1 ≤ P := Nat.one_le_two_pow
  have hQ : 1 ≤ Q := Nat.one_le_two_pow
  have h1 := uniStretch_le_cube hs hm
  have h2 : 12 * m ^ 3 * s ^ 2 ≤ 12 * (2 * P) ^ 3 * (2 * Q) ^ 2 := by
    gcongr
    · omega
    · omega
  have h3 : foldedStretchLimit s m ^ 2 ≤ (12 * (2 * P) ^ 3 * (2 * Q) ^ 2) ^ 2 :=
    Nat.pow_le_pow_left (h1.trans h2) 2
  have hR : (12 * (2 * P) ^ 3 * (2 * Q) ^ 2) ^ 2 = 147456 * (P ^ 6 * Q ^ 4) := by ring
  have hT : 2 ^ (18 + 6 * Nat.log 2 m + 4 * Nat.log 2 s) = 262144 * (P ^ 6 * Q ^ 4) := by
    rw [hPdef, hQdef, ← pow_mul, ← pow_mul, pow_add, pow_add]
    ring
  have hPQ : 1 ≤ P ^ 6 * Q ^ 4 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [hT]
  rw [hR] at h3
  omega

/-- The degree of the shortest quadratic tower: `[F : K] ≤ 37 (1 + log₂ m₀ + log₂ s)`. -/
theorem uniWorkingDegree_le_log {q s m : ℕ} (hq : 1 < q) (hs : 0 < s) (hm : 0 < m) :
    foldedWorkingDegree q s m ≤ 37 * (1 + Nat.log 2 m + Nat.log 2 s) := by
  obtain ⟨-, -, hw⟩ := universal_square_size (q := q) hs hm
  have hc : Nat.clog q (foldedStretchLimit s m ^ 2 + 2) ≤
      18 + 6 * Nat.log 2 m + 4 * Nat.log 2 s :=
    (Nat.clog_anti_left (by decide) hq).trans (Nat.clog_le_of_le_pow (uniStretch_sq_le hs hm))
  omega

/-- **Lemma 7.37** (size, numerical form). With `m₀ = m`, `s ≥ 1` and `q = |K| > 1`,
`h_* = b_r d_z [F : K] ≤ 1184 m₀⁴ s⁵ (1 + log₂ m₀ + log₂ s)`. -/
theorem uniSize_log_bound {q s m : ℕ} (hq : 1 < q) (hs : 0 < s) (hm : 0 < m) :
    foldedCycle s m * (foldedOrbitCount s m * foldedWorkingDegree q s m) ≤
      1184 * m ^ 4 * s ^ 5 * (1 + Nat.log 2 m + Nat.log 2 s) := by
  obtain ⟨h1, h2, -⟩ := universal_square_size (q := q) hs hm
  have hw := uniWorkingDegree_le_log hq hs hm
  calc foldedCycle s m * (foldedOrbitCount s m * foldedWorkingDegree q s m)
      ≤ 32 * m ^ 4 * s ^ 5 * foldedWorkingDegree q s m := h1.trans h2
    _ ≤ 32 * m ^ 4 * s ^ 5 * (37 * (1 + Nat.log 2 m + Nat.log 2 s)) :=
        Nat.mul_le_mul_left _ hw
    _ = 1184 * m ^ 4 * s ^ 5 * (1 + Nat.log 2 m + Nat.log 2 s) := by ring

namespace UniSquareData

variable {K F L M : Type} [Field K] [Field F] [Field L] [Field M] [Fintype K]
  [Algebra K F] [Algebra F L] [Algebra F M] [Algebra L M] [Algebra K M] {s l : ℕ}
  (D : UniSquareData K F L M s l)

/-- **Lemma 7.37** (size). For the choices of Construction 7.36 with `m₀ = l + 1` letters and
`s ≥ 1`: `h_* = b_r d_z [F : K] ≤ 2 s b_r² [F : K]` and
`h_* ≤ 1184 m₀⁴ s⁵ (1 + log₂ m₀ + log₂ s) = O(m₀⁴ s⁵ (1 + log m₀ + log s))`. -/
theorem size_le_log [IsScalarTower K F M] [FiniteDimensional K F] (hs : 0 < s) :
    D.size ≤ 2 * s * (D.m + 1) ^ 2 * finrank K F ∧
      D.size ≤ 1184 * (l + 1) ^ 4 * s ^ 5 * (1 + Nat.log 2 (l + 1) + Nat.log 2 s) := by
  refine ⟨?_, ?_⟩
  · rw [D.m_succ, D.degF]
    exact (D.size_le hs).1
  · rw [D.size_eq]
    exact uniSize_log_bound Fintype.one_lt_card hs (Nat.succ_pos l)

end UniSquareData

end Counting
