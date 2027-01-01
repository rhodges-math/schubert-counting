module

public import SchubertCounting.Paper.CountingProbePairUpdateUni
public import SchubertCounting.Paper.CountingProbePairRunAnswer

/-!
# The answers at the tuples of Construction 7.36 (proof of Theorem 6.12)

Let `T_X`, `T_Y` be the tuples of Construction 7.36 (inputs `K, s, m_F` and `K, 2ps, m_G`), with
probe tuples `S_X`, `S_Y`, and let `h` be a positive multiple of `h_0 = h_X h_Y`. Lemma 8.29 holds
for every exponent vector (`scalar_blocks_pair_uni`), and Proposition 8.35 holds for both lists
with `b = ps` (`yUpdates_uni`, `xUpdates_uni`). So the invertibility test at `α = 0` and the runs
give all answers.

* `pair_answers`: the answers of Theorem 6.12 at `(S_X, S_Y)`.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve ScalarBlocks

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {F L M F' L' M' : Type} [Field F]
  [Field L] [Field M] [Field F'] [Field L'] [Field M'] [Algebra K F] [Algebra K M] [Algebra F L]
  [Algebra F M] [Algebra L M] [Algebra K F'] [Algebra K M'] [Algebra F' L'] [Algebra F' M']
  [Algebra L' M'] [Fintype F] [Finite L] [Finite M] [IsScalarTower F L M] [IsScalarTower K F M]
  [Fintype F'] [Finite L'] [Finite M'] [IsScalarTower F' L' M'] [IsScalarTower K F' M']

/-- **The answers of Theorem 6.12 at the probe tuples.** Let `h > 0` be a multiple of `h_0`, let
`1 ≤ t ≤ s`, `b = ps`, and let every `|a_i| < 2^j`. Then
`A_a(𝖷, 𝖸)` is invertible exactly when `A_0(S_X, S_Y)` is invertible over `K`. If it is, a block
of `A_0(S_X, S_Y)⁻¹` that vanishes gives the answer `+∞`, and for a nonzero block `B` a run from
the initial table of `B` exists and every run stores the answer
`min_{i,j} ord_π([A_a(𝖷, 𝖸)⁻¹_{r,c}]_{ij})`. -/
theorem pair_answers {s mF mG h t : ℕ} (UX : UniSquareData K F L M s mF)
    (UY : UniSquareData K F' L' M' (2 * budget UX) mG) (hh : 0 < h)
    (hdiv : pairH0 UX UY ∣ h) (eX : Fin UX.size) (eY : Fin UY.size) (ht : 1 ≤ t) (hts : t ≤ s)
    (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K) {j : ℕ} (a : Fin mF ⊕ Fin mG → ℤ)
    (ha : ∀ l, |a l| < (2 : ℤ) ^ j) :
    (IsUnit (scalarOrdinarySquare C a h h) ↔
      IsUnit (pairMat0 C (probeX UX eX) (probeY UY eY))) ∧
    (IsUnit (pairMat0 C (probeX UX eX) (probeY UY eY)) → ∀ r c : Fin t,
      (pqBlock (Ring.inverse (pairMat0 C (probeX UX eX) (probeY UY eY))) r c = 0 →
        blockMinOrder (Ring.inverse (scalarOrdinarySquare C a h h)) r c = ⊤) ∧
      (pqBlock (Ring.inverse (pairMat0 C (probeX UX eX) (probeY UY eY))) r c ≠ 0 →
        (∃ T', RunRel (probeX UX eX) (probeY UY eY) eX eY (budget UX) j a (initTable
          (pqBlock (Ring.inverse (pairMat0 C (probeX UX eX) (probeY UY eY))) r c)
          (6 * budget UX)) T') ∧
        ∀ T', RunRel (probeX UX eX) (probeY UY eY) eX eY (budget UX) j a (initTable
          (pqBlock (Ring.inverse (pairMat0 C (probeX UX eX) (probeY UY eY))) r c)
          (6 * budget UX)) T' →
          blockMinOrder (Ring.inverse (scalarOrdinarySquare C a h h)) r c =
            (T'.ord : WithTop ℤ))) := by
  have hL : ∀ α, BlocksAgree C α h (probeX UX eX) (probeY UY eY) :=
    fun α => scalar_blocks_pair_uni UX UY hh hdiv eX eY ht hts C α
  have hb : 0 < budget UX :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Fin.pos eX)) (by omega)
  refine ⟨isUnit_answer C _ _ (hL 0) a, fun hU r c => ⟨fun hz =>
    zeroBlock_answer C _ _ (hL 0) a hU hz, fun hne =>
    runBlock_answer C _ _ eX eY (budget UX) (hL 0) (hL a)
      (yUpdates_uni UX UY hh hdiv eX eY ht hts C) (xUpdates_uni UX UY hh hdiv eX eY ht hts C)
      hb ha hU hne⟩⟩

end Counting.ProbePair
