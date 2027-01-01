module

public import SchubertCounting.Paper.CountingProbePairSolves

/-! # Lemma 8.31 at the tuples of Construction 7.36

In §8.4, `T_Y` is the tuple of Construction 7.36 with inputs `K, 2ps, m_G + 1` (`T_Y = U.tuple`,
of size `h_Y = U.size`, with size bound `U`'s `s = 2ps`) and `S_Y = probeTuple T_Y e`, of size
`q = (m_G + 2) h_Y`. Here `𝔅 = K`: the hypotheses are those of `BitStep.probe_products_uni` with
`𝔅 = K`, and `outputPreservation_uni` gives the conclusion of Proposition 7.48 for `T_Y` at every
generic size `h > 0` divisible by `h_Y`.

* `two_solves_column_uni`, `two_solves_row_uni`: **Lemma 8.31** (i), (ii) at `S_Y`.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin Preserve BitStep CentralMultivar

noncomputable section

variable {K F L M : Type} [Field K] [Field F] [Field L] [Field M] [Fintype K]
  [Algebra K F] [Algebra F L] [Algebra F M] [Algebra L M] [Algebra K M]
  [Fintype F] [Finite L] [Finite M] [IsScalarTower F L M] {s l : ℕ}

variable {E₀ E₂ : Type*} [DivisionRing E₀] [DivisionRing E₂] [Algebra F E₀] [Algebra F E₂]
  [Algebra L E₂] [Algebra M E₂] [IsScalarTower F L E₂] [IsScalarTower L M E₂]

variable {E Ω : Type} [DivisionRing E] [Algebra K E] [DivisionRing Ω]

local notation "ι" => mapL (algebraMap K E)

/-- **Lemma 8.31 (i) at `S_Y`.** Let `T_Y = U.tuple` be the tuple of Construction 7.36 with size
bound `s` (in §8.4, `s = 2ps`) and `S_Y` its probe tuple, under the hypotheses of
Proposition 7.40 with `𝔅 = K`, and let `h > 0` be divisible by `h_Y`. If `N(𝖸)` is invertible over
`E(π)` and `d + t ≤ s`, then `N(S_Y)` is invertible, and an integral solution over `E(π)` of
`(P N(𝖸)⁻¹ Q) x = P N(𝖸)⁻¹ η_c` gives an integral solution in `Mat_{nq × q}(K(π))` of
`(P ⊗ Id) N(S_Y)⁻¹ (Q ⊗ Id) x = (P ⊗ Id) N(S_Y)⁻¹ (η_c ⊗ Id)`. -/
theorem two_solves_column_uni (U : UniSquareData K F L M s l)
    [FiniteDimensional (Subring.center K) K] [FiniteDimensional (Subring.center E₀) E₀]
    (hs : 0 < s) (e₀ : K →+* E₀) (hc : HasCentralBasis e₀) (g : E₀ →+* E₂)
    (hg : ∀ x : F, g (algebraMap F E₀ x) = algebraMap F E₂ x)
    (he : ∀ x : K, g (e₀ (algebraMap K K x)) = algebraMap M E₂ (algebraMap K M x))
    (hb : Function.Bijective fun v : Fin U.d → K =>
      ∑ j, algebraMap M E₂ (U.basis j) * g (e₀ (v j)))
    (ρ : E₂ →+* E₂)
    (hρM : ∀ x : M, ρ (algebraMap M E₂ x) = algebraMap M E₂ (UniSquareData.frob F M x))
    (hρ : ρ^[foldedOrbitCount s (l + 1)] = id) (hρg : ∀ x, ρ (g x) = g x) {h : ℕ}
    (hh : 0 < h) (hdiv : U.size ∣ h) (e : Fin U.size) (G : LetterSplit K E Ω l h) {d t n : ℕ}
    (N : Option (Fin l) → Matrix (Fin d) (Fin d) (Laur K))
    (hN : IsUnit (evalLetters G.letter N)) (hdt : d + t ≤ s)
    (P : Matrix (Fin t) (Fin d) (Laur K)) (Q : Matrix (Fin d) (Fin n) (Laur K))
    (ηc : Fin d → Laur K)
    (hx : ∃ x : Fin n → Laur E, (∀ j, IsIntL (x j)) ∧
      (P.map ι * Ring.inverse (evalLetters G.letter N) * Q.map ι) *ᵥ x =
      (P.map ι * Ring.inverse (evalLetters G.letter N)) *ᵥ fun i => ι (ηc i)) :
    IsUnit (tensMat N (optLetter (probeTuple U.tuple e))) ∧
    ∃ x : Matrix (Fin n × Fin ((l + 2) * U.size)) (Fin ((l + 2) * U.size)) (Laur K), IsIntMat x ∧
      rankKronR P * Ring.inverse (tensMat N (optLetter (probeTuple U.tuple e))) * rankKronR Q * x =
        rankKronR P * Ring.inverse (tensMat N (optLetter (probeTuple U.tuple e))) * repeatCol ηc :=
  two_solves_column (outputPreservation_uni U hs e₀ hc g hg he hb ρ hρM hρ hρg hh hdiv) e G N hN
    hdt P Q ηc hx

/-- **Lemma 8.31 (ii) at `S_Y`.** Under the hypotheses of `two_solves_column_uni`, an integral
solution `y ∈ Mat_{1×n}(E(π))` of `y (P N(𝖸)⁻¹ Q) = η_r N(𝖸)⁻¹ Q` gives an integral solution in
`Mat_{q × nq}(K(π))` of `y (P ⊗ Id) N(S_Y)⁻¹ (Q ⊗ Id) = (η_r ⊗ Id) N(S_Y)⁻¹ (Q ⊗ Id)`. -/
theorem two_solves_row_uni (U : UniSquareData K F L M s l)
    [FiniteDimensional (Subring.center K) K] [FiniteDimensional (Subring.center E₀) E₀]
    (hs : 0 < s) (e₀ : K →+* E₀) (hc : HasCentralBasis e₀) (g : E₀ →+* E₂)
    (hg : ∀ x : F, g (algebraMap F E₀ x) = algebraMap F E₂ x)
    (he : ∀ x : K, g (e₀ (algebraMap K K x)) = algebraMap M E₂ (algebraMap K M x))
    (hb : Function.Bijective fun v : Fin U.d → K =>
      ∑ j, algebraMap M E₂ (U.basis j) * g (e₀ (v j)))
    (ρ : E₂ →+* E₂)
    (hρM : ∀ x : M, ρ (algebraMap M E₂ x) = algebraMap M E₂ (UniSquareData.frob F M x))
    (hρ : ρ^[foldedOrbitCount s (l + 1)] = id) (hρg : ∀ x, ρ (g x) = g x) {h : ℕ}
    (hh : 0 < h) (hdiv : U.size ∣ h) (e : Fin U.size) (G : LetterSplit K E Ω l h) {d t n : ℕ}
    (N : Option (Fin l) → Matrix (Fin d) (Fin d) (Laur K))
    (hN : IsUnit (evalLetters G.letter N)) (hdt : d + t ≤ s)
    (P : Matrix (Fin n) (Fin d) (Laur K)) (Q : Matrix (Fin d) (Fin t) (Laur K))
    (ηr : Fin d → Laur K)
    (hy : ∃ y : Fin n → Laur E, (∀ i, IsIntL (y i)) ∧
      y ᵥ* (P.map ι * Ring.inverse (evalLetters G.letter N) * Q.map ι) =
      ((fun i => ι (ηr i)) ᵥ* Ring.inverse (evalLetters G.letter N)) ᵥ* Q.map ι) :
    IsUnit (tensMat N (optLetter (probeTuple U.tuple e))) ∧
    ∃ y : Matrix (Fin ((l + 2) * U.size)) (Fin n × Fin ((l + 2) * U.size)) (Laur K), IsIntMat y ∧
      y * rankKronR (h := (l + 2) * U.size) P *
          Ring.inverse (tensMat N (optLetter (probeTuple U.tuple e))) * rankKronR Q =
        repeatRow ηr * Ring.inverse (tensMat N (optLetter (probeTuple U.tuple e))) * rankKronR Q :=
  two_solves_row (outputPreservation_uni U hs e₀ hc g hg he hb ρ hρM hρ hρg hh hdiv) e G N hN
    hdt P Q ηr hy

end

end Counting.ProbePair
