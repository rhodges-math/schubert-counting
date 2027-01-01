module

public import SchubertCounting.Paper.CountingProbePairBlocksLemma
public import SchubertCounting.Paper.CountingProbePairBlocksFit
public import SchubertCounting.Paper.CountingProbePairRunField

/-! # Lemma 8.29 at the tuples of Construction 7.36

With `T_X`, `T_Y` the tuples of Construction 7.36 for the inputs of (8.27) and `h` any positive
multiple of `h_0 = h_X h_Y`, Lemma 8.29 holds with no further hypotheses: the algebra `E ∋ Y_j`
is that of Proposition 5.31 (`realYAlgebra`), which satisfies the hypotheses of §7.3 at `T_X`
(`squareFit_realY`), and `𝔅 = K` satisfies them at `T_Y` (`squareFit_field`).
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin Preserve CentralMultivar BitStep

noncomputable section

variable {K : Type} [Field K] [Fintype K] {F L M F' L' M' : Type} [Field F] [Field L] [Field M]
  [Field F'] [Field L'] [Field M'] [Algebra K F] [Algebra K M] [Algebra F L] [Algebra F M]
  [Algebra L M] [Fintype F] [Finite L] [Finite M] [IsScalarTower F L M] [IsScalarTower K F M]
  [Algebra K F'] [Algebra K M'] [Algebra F' L'] [Algebra F' M'] [Algebra L' M'] [Fintype F']
  [Finite L'] [Finite M'] [IsScalarTower F' L' M'] [IsScalarTower K F' M']

/-- **Lemma 8.29.** Let `T_X = UX.tuple` and `T_Y = UY.tuple` be the tuples of Construction 7.36
with inputs `K, s, m_F + 1` and `K, 2ps, m_G + 1`, with probe tuples `S_X = probeX UX eX` and
`S_Y = probeY UY eY`, and let `h` be a positive multiple of `h_0 = h_X h_Y` (8.27). For a pencil
of size `1 ≤ t ≤ s`, the matrices `A_α(𝖷, 𝖸)`, `A_α(S_X, 𝖸)` and `A_α(S_X, S_Y)` are
simultaneously invertible, and when they are invertible, for every `r, c ≤ t` the blocks
`A_α(𝖷, 𝖸)⁻¹_{r,c}`, `A_α(S_X, 𝖸)⁻¹_{r,c}`, `A_α(S_X, S_Y)⁻¹_{r,c}` have the same minimum entry
order, possibly `+∞`. -/
theorem scalar_blocks_uni' {s mF mG h t : ℕ} (UX : UniSquareData K F L M s mF)
    (UY : UniSquareData K F' L' M' (2 * budget UX) mG) (hh : 0 < h) (hdiv : pairH0 UX UY ∣ h)
    (eX : Fin UX.size) (eY : Fin UY.size) (ht : 1 ≤ t) (hts : t ≤ s)
    (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K) (α : Fin mF ⊕ Fin mG → ℤ) :
    (IsUnit (scalarOrdinarySquare C α h h) ↔ IsUnit (midPencil C α (probeX UX eX) h)) ∧
      (IsUnit (midPencil C α (probeX UX eX) h) ↔
        IsUnit (pairPencil C α (probeX UX eX) (probeY UY eY))) ∧
      (IsUnit (scalarOrdinarySquare C α h h) → ∀ r c : Fin t,
        ScalarBlocks.blockMinOrder (Ring.inverse (scalarOrdinarySquare C α h h)) r c =
          ScalarBlocks.blockMinOrder (Ring.inverse (midPencil C α (probeX UX eX) h)) r c ∧
        ScalarBlocks.blockMinOrder (Ring.inverse (midPencil C α (probeX UX eX) h)) r c =
          ScalarBlocks.blockMinOrder
            (Ring.inverse (pairPencil C α (probeX UX eX) (probeY UY eY))) r c) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have hX : UX.size ∣ m + 1 := (Dvd.intro _ rfl).trans hdiv
  have hY : UY.size ∣ m + 1 := (Dvd.intro_left _ rfl).trans hdiv
  have hs : 0 < s := ht.trans hts
  have hb : 0 < 2 * budget UX :=
    Nat.mul_pos two_pos (Nat.mul_pos (probe_size_pos (Fin.pos eX)) hs)
  exact scalar_blocks (realYAlgebra K mF mG m) hh UX.tuple eX UY.tuple eY
    (squareFit_realY UX hs mF mG m hX) (squareFit_field UY hb hh hY) ht hts C α

/-- **Lemma 8.29, the pair `(𝖷, 𝖸)` against `(S_X, S_Y)`**, at the tuples of Construction 7.36
and every positive multiple `h` of `h_0`: `A_α(𝖷, 𝖸)` is invertible iff `A_α(S_X, S_Y)` is, and
then their inverse blocks `(r, c)` have the same minimum entry order, possibly `+∞`. -/
theorem scalar_blocks_pair_uni {s mF mG h t : ℕ} (UX : UniSquareData K F L M s mF)
    (UY : UniSquareData K F' L' M' (2 * budget UX) mG) (hh : 0 < h) (hdiv : pairH0 UX UY ∣ h)
    (eX : Fin UX.size) (eY : Fin UY.size) (ht : 1 ≤ t) (hts : t ≤ s)
    (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K) (α : Fin mF ⊕ Fin mG → ℤ) :
    (IsUnit (scalarOrdinarySquare C α h h) ↔
        IsUnit (pairPencil C α (probeX UX eX) (probeY UY eY))) ∧
      (IsUnit (scalarOrdinarySquare C α h h) → ∀ r c : Fin t,
        ScalarBlocks.blockMinOrder (Ring.inverse (scalarOrdinarySquare C α h h)) r c =
          ScalarBlocks.blockMinOrder
            (Ring.inverse (pairPencil C α (probeX UX eX) (probeY UY eY))) r c) := by
  obtain ⟨u1, u2, o⟩ := scalar_blocks_uni' UX UY hh hdiv eX eY ht hts C α
  exact ⟨u1.trans u2, fun hO r c => (o hO r c).1.trans (o hO r c).2⟩

end

end Counting.ProbePair
