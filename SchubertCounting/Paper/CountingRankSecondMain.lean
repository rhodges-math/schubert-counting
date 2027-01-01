module

public import SchubertCounting.Paper.CountingRankSecondLift
public import SchubertCounting.Paper.CountingRankSecondLeast
public import SchubertCounting.Paper.CountingRankSecondUpper
public import SchubertCounting.Paper.CountingRankStatements

/-!
# The maximum normalized rank over finite fields

Let `t` be the largest integer for which some substitution of size `h ≤ t + 1` has rank at least
`th`. If the rank is larger, rounding gives `t + 1`. If an improving product exists, the increase
followed by rounding gives `t + 1`. Otherwise the smallest maximizing subspace over `𝔻_K` exists
and descends to `𝔻`, and its defect is `n - t`.

* `secondMat_eq_tensMat`: `M(Y) = ∑_i C_i ⊗ Y_i` over `𝔻_K`;
* `secondRankAt_of_finite`: **the maximum normalized rank** for a finite field `k`;
* `secondRank_holds`: the statement `SecondRank`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

/-- `M(Y) = ∑_i C_i ⊗ Y_i` with the coefficients extended to `𝔻_K`. -/
theorem secondMat_eq_tensMat {k : Type} [Field k] {r n : ℕ} {F : Type} [Fintype F]
    (K : Type) [Field K] [Algebra k K] (C : F → Matrix (Fin n) (Fin n) (SkewD k r)) {h : ℕ}
    (Y : F → Matrix (Fin h) (Fin h) K) : secondMat K C Y = tensMat (extC K C) Y := rfl

/-- **The maximum normalized rank** for a finite field `k`. -/
theorem secondRankAt_of_finite {k : Type} [Field k] [Finite k] {r n : ℕ} {F : Type}
    [Fintype F] (C : F → Matrix (Fin n) (Fin n) (SkewD k r)) : ∃ t L, SecondRankAt C t L := by
  classical
  let P : ℕ → Prop := fun t => ∃ h, 0 < h ∧ h ≤ t + 1 ∧ SecRankAt C h (t * h)
  have hP0 : P 0 := ⟨1, one_pos, le_refl _, k, inferInstance, inferInstance, inferInstance,
    fun _ => 0, by rw [zero_mul]; exact Nat.zero_le _⟩
  have hPn : ∀ t, P t → t ≤ n := by
    rintro t ⟨h, hh, -, K, _, _, _, Y, hY⟩
    have := rightRank_le_card (tensMat (extC K C) Y)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    exact Nat.le_of_mul_le_mul_right (hY.trans this) hh
  set t0 := Nat.findGreatest P n
  have hP : P t0 := Nat.findGreatest_spec (P := P) (Nat.zero_le n) hP0
  have hnot : ¬ P (t0 + 1) := fun h1 =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self t0) (hPn _ h1) h1
  have hbig : ∀ h, 0 < h → SecRankAt C h (t0 * h + 1) → False := by
    intro h hh hR
    obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
    have hb := secBlocksAt_of_rank (t := t0 + 1) hR (by rw [Nat.add_sub_cancel]; omega)
    exact hnot (exists_small_of_blocks (by omega) _ hh hb)
  obtain ⟨h, hh, hht, K, _, _, _, Y, hY⟩ := hP
  have hle : rightRank (tensMat (extC K C) Y) = t0 * h := by
    refine le_antisymm ?_ hY
    by_contra hgt
    exact hbig h hh ⟨K, inferInstance, inferInstance, inferInstance, Y, by omega⟩
  by_cases himp : ∃ js x d, WongChain (tensMat (extC K C) Y) (dirMat (extC K C)) js x ∧
      dirMat (extC K C) d *ᵥ x ∉ LinearMap.range (mulVecRight (tensMat (extC K C) Y))
  · exfalso
    obtain ⟨js, x, d, hc, hd⟩ := himp
    have hR := secRankAt_increase Y hc d hd
    rw [hle, mul_assoc] at hR
    exact hbig _ (Nat.mul_pos hh (Nat.succ_pos _)) hR
  · push Not at himp
    obtain ⟨L, hLd, hLmax, hLleast⟩ := exists_least_of_noImprove (extC K C) Y
      (by simpa using hh) (by simpa using hle) himp
    have : Finite K := Module.finite_of_finite k
    obtain ⟨L0, h0, hmax0, hleast0⟩ := descend C ((n : ℤ) - t0) ⟨L, hLd, hLmax, hLleast⟩
    refine ⟨t0, L0, ?_, ⟨h, K, inferInstance, inferInstance, inferInstance, Y, hh, hht, hle⟩,
      by rw [h0]; ring, fun L' => by rw [h0]; exact hmax0 L',
      fun L' hL' => hleast0 L' (hL'.trans h0)⟩
    intro h' K' _ _ _ Y'
    exact rank_secondMat_le_of (by rw [h0]; ring) Y'

/-- **The maximum normalized rank** (`SecondRank`, `k` finite). -/
theorem secondRank_holds : SecondRank := by
  intro k _ _ r n F _ C
  exact secondRankAt_of_finite C

end Counting
