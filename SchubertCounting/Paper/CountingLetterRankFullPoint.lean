module

public import SchubertCounting.Paper.CountingLetterRankAffine
public import SchubertCounting.Paper.CountingLetterRankFull
public import SchubertCounting.Paper.CountingRankNormAlgo
public import Mathlib.Data.Nat.Log

/-! # Full affine substitutions over small finite extensions

Rank improvement and rounding use a finite working field large enough for the
trial scalars. A logarithmic-degree extension suffices, and the last-group
pencil can be specialized affinely in the same field.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields Module

noncomputable section

variable {k ι : Type} [Field k] [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  {r s : ℕ}

/-- A finite field has a Galois extension of logarithmic degree with more than the requested
number of elements. -/
theorem exists_log_degree_field [Finite k] (N : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra k K)
      (_ : FiniteDimensional k K) (_ : IsGalois k K),
      finrank k K = Nat.log 2 N + 1 ∧ N < Fintype.card K := by
  let d := Nat.log 2 N + 1
  let _ : NeZero d := ⟨by dsimp [d]; omega⟩
  let _ : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  let K := FiniteField.Extension k (ringChar k) d
  refine ⟨K, inferInstance, Fintype.ofFinite _, inferInstance, inferInstance, inferInstance,
    FiniteField.finrank_extension k _ d, ?_⟩
  rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension]
  have h₂ : 2 ≤ Nat.card k := Finite.one_lt_card
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).trans_le (Nat.pow_le_pow_left h₂ d)

/-- A full last-group pencil admits a small full affine substitution over any sufficiently large
finite Galois extension. -/
theorem exists_letterAffine_over (C : Option ι → Matrix (Fin s) (Fin s) (SkewD k r))
    (hC : IsUnit (evalDivisionPencil FreeExtension.coeffIncl C FreeExtension.letter))
    (K : Type) [Field K] [Fintype K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    (hK : max (normRankTrialBound s) ((s + 1) * (s + 1)) < Fintype.card K) :
    ∃ (h : ℕ) (Z : ι → Matrix (Fin h) (Fin h) K),
      0 < h ∧ h ≤ s + 1 ∧ IsUnit (secondMat K C (optLetter Z)) := by
  let O := stdNormRankOps (K := K) (extC K C)
  have hTrial : normRankTrialBound s < O.trials.length := by
    simpa [O, stdNormRankOps, Finset.length_toList] using (le_max_left ..).trans_lt hK
  obtain ⟨hh, hcap, hRank, L, hL⟩ := normRankAlgo_secondRankAt C O (stdNormRankOps_spec _) hTrial
  have hn := (isUnit_iff_rightNullity_eq_zero _).mp hC
  have he := rightRank_add_rightNullity (evalDivisionPencil FreeExtension.coeffIncl C
    FreeExtension.letter)
  rw [hn, Nat.add_zero, Fintype.card_fin, secondRankAt_eq_letterRank C hL] at he
  rw [he] at hcap hRank
  let h := (normRankAlgo O s).1
  let Y := (normRankAlgo O s).2
  have hFull : IsUnit (secondMat K C Y) := by
    rw [isUnit_iff_rightNullity_eq_zero]
    have hdim := rightRank_add_rightNullity (secondMat K C Y)
    change rightRank (secondMat K C Y) = s * h at hRank
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hRank] at hdim
    change s * h + rightNullity (secondMat K C Y) = s * h at hdim
    exact Nat.add_left_cancel (hdim.trans (Nat.add_zero (s * h)).symm)
  have hT : s * h + h < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ]
    calc
      s * h + h = (s + 1) * h := by ring
      _ ≤ (s + 1) * (s + 1) := Nat.mul_le_mul_left _ hcap
      _ < Fintype.card K := (le_max_right ..).trans_lt hK
  obtain ⟨Z, hZ⟩ := exists_secondMat_affine C Y hFull Finset.univ hT
  exact ⟨h, Z, hh, hcap, hZ⟩

/-- A full affine pencil in the last group has a full substitution of size at most (s+1)
over a finite extension of logarithmic degree. -/
theorem exists_letterAffine [Finite k] (C : Option ι → Matrix (Fin s) (Fin s) (SkewD k r))
    (hC : IsUnit (evalDivisionPencil FreeExtension.coeffIncl C FreeExtension.letter)) :
    ∃ (h : ℕ) (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra k K)
      (_ : FiniteDimensional k K) (Z : ι → Matrix (Fin h) (Fin h) K),
      0 < h ∧ h ≤ s + 1 ∧
        finrank k K = Nat.log 2 (max (normRankTrialBound s) ((s + 1) * (s + 1))) + 1 ∧
      IsUnit (secondMat K C (optLetter Z)) := by
  obtain ⟨K, _, _, _, _, _, hd, hK⟩ := exists_log_degree_field (k := k) _
  obtain ⟨h, Z, hh, hSize, hZ⟩ := exists_letterAffine_over C hC K hK
  exact ⟨h, K, inferInstance, inferInstance, inferInstance, inferInstance, Z, hh, hSize, hd, hZ⟩

end

end Counting
