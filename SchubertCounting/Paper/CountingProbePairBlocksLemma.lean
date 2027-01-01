module

public import SchubertCounting.Paper.CountingProbePairBlocksFirst

/-! # Lemma 8.29

For every positive multiple `h` of `h_0` (8.27), the matrices `A_α(𝖷, 𝖸)` of Theorem 6.12,
`A_α(S_X, 𝖸)` and `A_α(S_X, S_Y)` of (8.28) are simultaneously invertible, and when they are
invertible, for every `r, c ≤ t` the blocks `A_α(𝖷, 𝖸)⁻¹_{r,c}`, `A_α(S_X, 𝖸)⁻¹_{r,c}` and
`A_α(S_X, S_Y)⁻¹_{r,c}` have the same minimum entry order, possibly `+∞`.

`scalar_blocks` states the lemma for the division algebra `E ∋ Y_j` of Proposition 5.31
(`R : YAlgebra K m_F m_G h`) and tuples `T_X`, `T_Y` satisfying the hypotheses of §7.3 for
`𝔅 = E` with size bound `s` and for `𝔅 = K` with size bound `2ps` (`SquareFit`, the form of
Proposition 7.40 used in Proposition 7.48). `scalar_blocks_pair` is the comparison of `(𝖷, 𝖸)`
with `(S_X, S_Y)`, and `scalar_blocks_uni` the lemma at the tuples of Construction 7.36 with the
inputs of (8.27).
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin Preserve CentralMultivar BitStep

noncomputable section

variable {K : Type} [Field K]

/-- **Lemma 8.29.** Let `E ∋ Y_j` be the division algebra of Proposition 5.31 with splitting
over `Ω` at the size `h > 0` (`R`), let `T_X` satisfy the hypotheses of §7.3 for `𝔅 = E` with
size bound `s`, and `T_Y` those for `𝔅 = K` with size bound `2ps`, `p = (m_F + 2) n_X`, both at
the generic size `h`. Let `S_X`, `S_Y` be their probe tuples. For a pencil of size `1 ≤ t ≤ s`
the matrices `A_α(𝖷, 𝖸)`, `A_α(S_X, 𝖸)` and `A_α(S_X, S_Y)` are simultaneously invertible, and
when they are invertible their inverse blocks `(r, c)` have the same minimum entry order,
possibly `+∞`. -/
theorem scalar_blocks {mF mG h nX nY s t : ℕ} (R : YAlgebra K mF mG h) (hh : 0 < h)
    (TX : Fin mF → Matrix (Fin nX) (Fin nX) K) (eX : Fin nX)
    (TY : Fin mG → Matrix (Fin nY) (Fin nY) K) (eY : Fin nY)
    (hFX : SquareFit R.E TX s h) (hFY : SquareFit K TY (2 * (probeSize mF nX * s)) h)
    (ht : 1 ≤ t) (hts : t ≤ s) (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) :
    (IsUnit (scalarOrdinarySquare C α h h) ↔ IsUnit (midPencil C α (probeTuple TX eX) h)) ∧
      (IsUnit (midPencil C α (probeTuple TX eX) h) ↔
        IsUnit (pairPencil C α (probeTuple TX eX) (probeTuple TY eY))) ∧
      (IsUnit (scalarOrdinarySquare C α h h) → ∀ r c : Fin t,
        ScalarBlocks.blockMinOrder (Ring.inverse (scalarOrdinarySquare C α h h)) r c =
          ScalarBlocks.blockMinOrder (Ring.inverse (midPencil C α (probeTuple TX eX) h)) r c ∧
        ScalarBlocks.blockMinOrder (Ring.inverse (midPencil C α (probeTuple TX eX) h)) r c =
          ScalarBlocks.blockMinOrder
            (Ring.inverse (pairPencil C α (probeTuple TX eX) (probeTuple TY eY))) r c) := by
  have hnX : 0 < nX := Fin.pos eX
  have hp : 1 ≤ probeSize mF nX := probe_size_pos hnX
  have hsize : t * probeSize mF nX ≤ 2 * (probeSize mF nX * s) := by
    have := Nat.mul_le_mul_right (probeSize mF nX) hts
    rw [Nat.mul_comm (probeSize mF nX) s]
    omega
  obtain ⟨u1, o1⟩ := first_blocks R hh TX eX hFX ht hts C α
  obtain ⟨u2, o2⟩ := second_blocks eY hFY hh ht hp hsize C α (probeTuple TX eX)
  exact ⟨u1, u2, fun hO r c => ⟨o1 hO r c, o2 (u1.mp hO) r c⟩⟩

/-- **Lemma 8.29, the pair `(𝖷, 𝖸)` against `(S_X, S_Y)`.** Under the hypotheses of
`scalar_blocks`, `A_α(𝖷, 𝖸)` is invertible iff `A_α(S_X, S_Y)` is, and then the inverse blocks
`(r, c)` have the same minimum entry order, possibly `+∞`. -/
theorem scalar_blocks_pair {mF mG h nX nY s t : ℕ} (R : YAlgebra K mF mG h) (hh : 0 < h)
    (TX : Fin mF → Matrix (Fin nX) (Fin nX) K) (eX : Fin nX)
    (TY : Fin mG → Matrix (Fin nY) (Fin nY) K) (eY : Fin nY)
    (hFX : SquareFit R.E TX s h) (hFY : SquareFit K TY (2 * (probeSize mF nX * s)) h)
    (ht : 1 ≤ t) (hts : t ≤ s) (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) :
    (IsUnit (scalarOrdinarySquare C α h h) ↔
        IsUnit (pairPencil C α (probeTuple TX eX) (probeTuple TY eY))) ∧
      (IsUnit (scalarOrdinarySquare C α h h) → ∀ r c : Fin t,
        ScalarBlocks.blockMinOrder (Ring.inverse (scalarOrdinarySquare C α h h)) r c =
          ScalarBlocks.blockMinOrder
            (Ring.inverse (pairPencil C α (probeTuple TX eX) (probeTuple TY eY))) r c) := by
  obtain ⟨u1, u2, o⟩ := scalar_blocks R hh TX eX TY eY hFX hFY ht hts C α
  exact ⟨u1.trans u2, fun hO r c => (o hO r c).1.trans (o hO r c).2⟩

section Uni

variable [Fintype K] {F L M F' L' M' : Type} [Field F] [Field L] [Field M] [Field F'] [Field L']
  [Field M'] [Algebra K F] [Algebra K M] [Algebra F L] [Algebra F M] [Algebra L M]
  [Fintype F] [Finite L] [Finite M] [IsScalarTower F L M] [Algebra K F'] [Algebra K M']
  [Algebra F' L'] [Algebra F' M'] [Algebra L' M'] [Fintype F'] [Finite L'] [Finite M']
  [IsScalarTower F' L' M']

omit [Finite M] [IsScalarTower F L M] [Finite M'] [IsScalarTower F' L' M'] in
/-- **Lemma 8.29 at the tuples of Construction 7.36.** Let `T_X = UX.tuple` (inputs `K, s, m_F`)
and `T_Y = UY.tuple` (inputs `K, 2ps, m_G`), with probe tuples `S_X = probeX UX eX` and
`S_Y = probeY UY eY`, and let `h` be a positive multiple of `h_0 = h_X h_Y` (8.27). If `T_X`
satisfies the hypotheses of §7.3 for the division algebra `E ∋ Y_j` of Proposition 5.31 at `h`
and `T_Y` those for `𝔅 = K` (both given by `squareFit_uni` from the hypotheses of
Proposition 7.40), then the conclusions of `scalar_blocks` hold. -/
theorem scalar_blocks_uni {s mF mG h t : ℕ} (UX : UniSquareData K F L M s mF)
    (UY : UniSquareData K F' L' M' (2 * budget UX) mG) (R : YAlgebra K mF mG h) (hh : 0 < h)
    (hdiv : pairH0 UX UY ∣ h) (eX : Fin UX.size) (eY : Fin UY.size)
    (hFX : ∀ h', 0 < h' → UX.size ∣ h' → SquareFit R.E UX.tuple s h')
    (hFY : ∀ h', 0 < h' → UY.size ∣ h' → SquareFit K UY.tuple (2 * budget UX) h')
    (ht : 1 ≤ t) (hts : t ≤ s) (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) :
    (IsUnit (scalarOrdinarySquare C α h h) ↔ IsUnit (midPencil C α (probeX UX eX) h)) ∧
      (IsUnit (midPencil C α (probeX UX eX) h) ↔
        IsUnit (pairPencil C α (probeX UX eX) (probeY UY eY))) ∧
      (IsUnit (scalarOrdinarySquare C α h h) → ∀ r c : Fin t,
        ScalarBlocks.blockMinOrder (Ring.inverse (scalarOrdinarySquare C α h h)) r c =
          ScalarBlocks.blockMinOrder (Ring.inverse (midPencil C α (probeX UX eX) h)) r c ∧
        ScalarBlocks.blockMinOrder (Ring.inverse (midPencil C α (probeX UX eX) h)) r c =
          ScalarBlocks.blockMinOrder
            (Ring.inverse (pairPencil C α (probeX UX eX) (probeY UY eY))) r c) :=
  scalar_blocks R hh UX.tuple eX UY.tuple eY
    (hFX h hh ((Dvd.intro _ rfl).trans hdiv)) (hFY h hh ((Dvd.intro_left _ rfl).trans hdiv))
    ht hts C α

end Uni

end

end Counting.ProbePair
