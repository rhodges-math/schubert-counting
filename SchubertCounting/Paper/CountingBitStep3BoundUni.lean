module

public import SchubertCounting.Paper.CountingBitStep3BoundLemma
public import SchubertCounting.Paper.CountingPreserve2Uni

/-! # Lemma 8.3 at the tuple of Construction 7.36

Fix `m_* ≥ 1` and `s ≥ 1`, and let `T = (T_1, …, T_{m_*})` be the tuple of size `h_*` from
Construction 7.36 for `K`, `s`, `m_* + 1` (`U.tuple` for `U : UniSquareData K F L M s l` with
`l = m_*`). Proposition 7.40 is `SquareTest e₀ U.tuple s h` for every positive multiple `h` of
`h_*` (`Preserve.squareTest_uni_at`), so the general form `bit_bound_at` applies.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

variable {K F L M : Type} [Field K] [Field F] [Field L] [Field M] [Fintype K]
  [Algebra K F] [Algebra F L] [Algebra F M] [Algebra L M] [Algebra K M]
  [Fintype F] [Finite L] [Finite M] [IsScalarTower F L M] {s l : ℕ}

variable {E : Type} {E₀ E₂ : Type*} [DivisionRing E] [DivisionRing E₀] [DivisionRing E₂]
  [Algebra K E] [Algebra F E₀] [Algebra F E₂] [Algebra L E₂] [Algebra M E₂]
  [IsScalarTower F L E₂] [IsScalarTower L M E₂]

/-- **Lemma 8.3 (the bit bound) at the tuple of Construction 7.36.** Under the hypotheses of
`UniSquareData.full_square_test`, with `𝔅_F` free over `𝔅` on elements commuting with `𝔅` and
`𝖦` of size `h > 0` divisible by `h_*`: let `A` be an affine linear pencil of size `1 ≤ a ≤ s`
over `𝔅(π)` with `A(𝖦)` invertible. For every `ε ∈ {0,1}^{m_*+1}` the matrix `A_ε(𝖦)` of
(8.4) is invertible, and for every row `η_r` and column `η_c` of length `a` over `𝔅(π)` the
products `(η_r ⊗ Id_h) A(𝖦)⁻¹ (η_c ⊗ Id_h)` and `(η_r ⊗ Id_h) A_ε(𝖦)⁻¹ (η_c ⊗ Id_h)` are both
zero or have minimum entry orders differing by at most `a`. -/
theorem bit_bound_uni_at (U : UniSquareData K F L M s l)
    [FiniteDimensional (Subring.center E) E] [FiniteDimensional (Subring.center E₀) E₀]
    (hs : 0 < s) (e₀ : E →+* E₀) (hc : HasCentralBasis e₀) (g : E₀ →+* E₂)
    (hg : ∀ x : F, g (algebraMap F E₀ x) = algebraMap F E₂ x)
    (he : ∀ x : K, g (e₀ (algebraMap K E x)) = algebraMap M E₂ (algebraMap K M x))
    (hb : Function.Bijective fun v : Fin U.d → E =>
      ∑ j, algebraMap M E₂ (U.basis j) * g (e₀ (v j)))
    (ρ : E₂ →+* E₂)
    (hρM : ∀ x : M, ρ (algebraMap M E₂ x) = algebraMap M E₂ (UniSquareData.frob F M x))
    (hρ : ρ^[foldedOrbitCount s (l + 1)] = id) (hρg : ∀ x, ρ (g x) = g x) {h : ℕ}
    (hh : 0 < h) (hdiv : U.size ∣ h) {a : ℕ}
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) (Laur E)) (ha : 1 ≤ a) (has : a ≤ s)
    (hA : IsUnit (genEval A h)) (ε : Option (Fin l) → Bool) :
    IsUnit (genEval (bitPencil ε A) h) ∧ ∀ ηr ηc : Fin a → Laur E,
      (genOut (bitPencil ε A) h ηr ηc = 0 ↔ genOut A h ηr ηc = 0) ∧
      (genOut A h ηr ηc ≠ 0 → ∃ d d' : ℤ, minOrd (genOut A h ηr ηc) = d ∧
        minOrd (genOut (bitPencil ε A) h ηr ηc) = d' ∧ |d' - d| ≤ a) :=
  bit_bound_at hc (squareTest_uni_at U hs e₀ g hg he hb ρ hρM hρ hρg hh hdiv) hs hh A ha has hA ε

/-- **Lemma 8.3 at the tuple of Construction 7.36**, for every pencil of size `1 ≤ a ≤ s`
(`BitBound`). -/
theorem bitBound_uni_at (U : UniSquareData K F L M s l)
    [FiniteDimensional (Subring.center E) E] [FiniteDimensional (Subring.center E₀) E₀]
    (hs : 0 < s) (e₀ : E →+* E₀) (hc : HasCentralBasis e₀) (g : E₀ →+* E₂)
    (hg : ∀ x : F, g (algebraMap F E₀ x) = algebraMap F E₂ x)
    (he : ∀ x : K, g (e₀ (algebraMap K E x)) = algebraMap M E₂ (algebraMap K M x))
    (hb : Function.Bijective fun v : Fin U.d → E =>
      ∑ j, algebraMap M E₂ (U.basis j) * g (e₀ (v j)))
    (ρ : E₂ →+* E₂)
    (hρM : ∀ x : M, ρ (algebraMap M E₂ x) = algebraMap M E₂ (UniSquareData.frob F M x))
    (hρ : ρ^[foldedOrbitCount s (l + 1)] = id) (hρg : ∀ x, ρ (g x) = g x) {h : ℕ}
    (hh : 0 < h) (hdiv : U.size ∣ h) {a : ℕ} (ha : 1 ≤ a) (has : a ≤ s) :
    BitBound E l h a :=
  bitBound_at hc (squareTest_uni_at U hs e₀ g hg he hb ρ hρM hρ hρg hh hdiv) hs hh ha has

end Counting.BitStep
