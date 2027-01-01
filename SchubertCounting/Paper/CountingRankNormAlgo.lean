module

public import SchubertCounting.Paper.CountingRankNormAlgoRun
public import SchubertCounting.Paper.CountingRankSecondMain

/-!
# The algorithmic clause of the maximum normalized rank

Given linear systems for the entries of the `C_i`, one can find the smallest maximizing subspace
and a maximizing substitution of size `h ≤ t + 1` in deterministic polynomial time. The working
field `K` is chosen at the outset large enough for the largest of the trial lists, using the
polynomial bounds with `t ≤ r`. The cyclic extensions used in rounding are discarded after
returning the substitution entries to `K`.

* `normRankAlgo_secondRankAt`: **correctness over `𝔻`**: for a finite Galois extension `K` of
  `k` and subroutines meeting `NormRankOps.Spec` with more than `n (n + 1) (n (n + 1) + 1) + 1`
  trial scalars, the algorithm returns `t` and a substitution of size `h ≤ t + 1` over `K`
  attaining rank `th`, and `t` is the maximum normalized rank (`SecondRankAt`);
* `stdNormRankOps`, `stdNormRankOps_spec`: over a finite field `K`, subroutines meeting the
  specification exist: all of `K` as trials, the rank, a shortest improving product (length
  `≤ rank`), and the rounding to whole blocks.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {k : Type} [Field k] {r n : ℕ} {F : Type} [Fintype F] [DecidableEq F]

/-- **The algorithm for the maximum normalized rank is correct.** -/
theorem normRankAlgo_secondRankAt (C : F → Matrix (Fin n) (Fin n) (SkewD k r)) {K : Type} [Field K]
    [Algebra k K] [FiniteDimensional k K] [IsGalois k K] (O : NormRankOps K F)
    (hO : O.Spec (extC K C)) (hB : normRankTrialBound n < O.trials.length) :
    0 < (normRankAlgo O n).1 ∧ (normRankAlgo O n).1 ≤ normRankAlgoValue O n + 1 ∧
      rightRank (secondMat K C (normRankAlgo O n).2) =
        normRankAlgoValue O n * (normRankAlgo O n).1 ∧
      ∃ L, SecondRankAt C (normRankAlgoValue O n) L := by
  obtain ⟨h1, h2, h3, h4⟩ := normRankAlgo_spec hO hB
  obtain ⟨L, hLd, hLmax, hLleast⟩ := exists_least_of_noImprove (extC K C) (normRankAlgo O n).2
    (by simpa using h1) (by simpa using h3) h4
  obtain ⟨L0, h0, hmax0, hleast0⟩ :=
    descend C ((n : ℤ) - normRankAlgoValue O n) ⟨L, hLd, hLmax, hLleast⟩
  refine ⟨h1, h2, h3, L0, ?_, ⟨(normRankAlgo O n).1, K, inferInstance, inferInstance, inferInstance,
    (normRankAlgo O n).2, h1, h2, h3⟩, by rw [h0]; ring, fun L' => by rw [h0]; exact hmax0 L',
    fun L' hL' => hleast0 L' (hL'.trans h0)⟩
  intro h' K' _ _ _ Y'
  exact rank_secondMat_le_of (by rw [h0]; ring) Y'

section Std

variable {K : Type} [Field K] [Fintype K]
  (C : F → Matrix (Fin n) (Fin n) (SkewD K r))

open Classical in
/-- The subroutines over a finite field `K`: all of `K` as trials, the rank, a shortest
improving product, and the rounding to whole blocks. -/
noncomputable def stdNormRankOps : NormRankOps K F where
  trials := Finset.univ.toList
  rk _ Y := rightRank (tensMat C Y)
  imp h Y :=
    if hc : ∃ p : Σ len : ℕ, Fin (len + 1) → F × Fin h × Fin h,
        (∃ xs, IsImpSeq (tensMat C Y) (dirMat C) xs p.2) ∧ p.1 ≤ rightRank (tensMat C Y)
    then some (Classical.choose hc) else none
  round _ Y t := if hc : ∃ Y', HasBlocks (tensMat C Y') t then Classical.choose hc else Y

/-- **The subroutines exist** over a finite field. -/
theorem stdNormRankOps_spec : (stdNormRankOps C).Spec C where
  nodup := Finset.nodup_toList _
  rk_eq _ _ := rfl
  imp_some h Y len ds hI := by
    simp only [stdNormRankOps] at hI
    split_ifs at hI with hc
    have hs := Classical.choose_spec hc
    rw [Option.some.inj hI] at hs
    exact hs
  imp_none h Y hI js x d hc := by
    simp only [stdNormRankOps] at hI
    split_ifs at hI with hc'
    by_contra hd
    obtain ⟨len, xs, ds, hseq, hlen⟩ := exists_short_seq ⟨js, x, d, hc, hd⟩
    exact hc' ⟨⟨len, ds⟩, ⟨xs, hseq⟩, hlen⟩
  round_spec h Y t hh hn hr := by
    have hY : ∃ Y' : F → Matrix (Fin h) (Fin h) K, HasBlocks (tensMat C Y') t := by
      obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
      obtain ⟨L, _, _, σ, hfin, hσ⟩ := exists_cyclic K (m + 1)
      have hK : n * (m + 1) < Fintype.card K := by
        simpa [stdNormRankOps, Finset.length_toList] using hn
      exact exists_round σ hfin hσ C Y hK hr
    simp only [stdNormRankOps, hY, ↓reduceDIte]
    exact Classical.choose_spec hY

end Std

end Counting
