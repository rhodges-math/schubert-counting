module

public import SchubertCounting.Paper.CountingPreserve2OutOrders
public import SchubertCounting.Paper.CountingUniSquareTest

/-! # Proposition 7.48 and the preservation of determinant orders at the tuple of
Construction 7.36

Proposition 7.40 (`UniSquareData.full_square_test`) is exactly `SquareTest e₀ D.tuple s h` for
every positive `h` divisible by `h_*` (`squareTest_uni_at`). This gives Proposition 7.48
and the preservation of determinant orders for the tuple
`T = (T_1, …, T_{m₀-1})` of Construction 7.36 (`preservation_outOrders_uni_at`).

The structure `HasCentralBasis e₀` of `𝔅_F = 𝔅 ⊗_K F` used in Lemma 7.43 is a hypothesis: the
hypotheses of `full_square_test` describe `𝔅_F` only through `e₀`, the inclusion into
`𝔅_{F^{(d_z)}}` and the Frobenius over `F`.
-/

@[expose] public section

namespace Counting.Preserve

open Matrix Module SkewFields CentralMultivar FixedJoin

variable {K F L M : Type} [Field K] [Field F] [Field L] [Field M] [Fintype K]
  [Algebra K F] [Algebra F L] [Algebra F M] [Algebra L M] [Algebra K M]
  [Fintype F] [Finite L] [Finite M] [IsScalarTower F L M] {s l : ℕ}

variable {E E₀ E₂ : Type*} [DivisionRing E] [DivisionRing E₀] [DivisionRing E₂]
  [Algebra K E] [Algebra F E₀] [Algebra F E₂] [Algebra L E₂] [Algebra M E₂]
  [IsScalarTower F L E₂] [IsScalarTower L M E₂]

/-- **Proposition 7.40 as a square test.** Under the hypotheses of
`UniSquareData.full_square_test`, the tuple of Construction 7.36 passes the square test at every
positive size `h` divisible by `h_*`. -/
theorem squareTest_uni_at (D : UniSquareData K F L M s l)
    [FiniteDimensional (Subring.center E) E] [FiniteDimensional (Subring.center E₀) E₀]
    (hs : 0 < s) (e₀ : E →+* E₀) (g : E₀ →+* E₂)
    (hg : ∀ x : F, g (algebraMap F E₀ x) = algebraMap F E₂ x)
    (he : ∀ x : K, g (e₀ (algebraMap K E x)) = algebraMap M E₂ (algebraMap K M x))
    (hb : Function.Bijective fun v : Fin D.d → E =>
      ∑ j, algebraMap M E₂ (D.basis j) * g (e₀ (v j)))
    (ρ : E₂ →+* E₂)
    (hρM : ∀ x : M, ρ (algebraMap M E₂ x) = algebraMap M E₂ (UniSquareData.frob F M x))
    (hρ : ρ^[foldedOrbitCount s (l + 1)] = id) (hρg : ∀ x, ρ (g x) = g x) {h : ℕ}
    (hh : 0 < h) (hdiv : D.size ∣ h) : SquareTest e₀ D.tuple s h :=
  fun _ ha A => D.full_square_test hs e₀ g hg he hb ρ hρM hρ hρg A ha hh hdiv

/-- **Proposition 7.48 at the tuple `T` of Construction 7.36.** Under the hypotheses of
`UniSquareData.full_square_test`, with `𝔅_F` free over `𝔅` on elements commuting with `𝔅`, let
`S` be a tuple of size `p ≥ 1` over `K` at which every pencil over `𝔅` of size at most `s`
invertible at `T` is invertible. For a pencil `A` of size `1 ≤ a ≤ s` with `A(𝖦)` invertible at
size `h` (`h > 0`, `h_* ∣ h`) and a row `η_r` and column `η_c`, `A(T)` and `A(S)` are
invertible, the outputs at `𝖦`, `T` and `S` have the same minimum entry order, and their initial
matrices are invertible if `f(𝖦) ≠ 0`. -/
theorem preservation_outOrders_uni_at (D : UniSquareData K F L M s l)
    [FiniteDimensional (Subring.center E) E] [FiniteDimensional (Subring.center E₀) E₀]
    (hs : 0 < s) (e₀ : E →+* E₀) (hc : HasCentralBasis e₀) (g : E₀ →+* E₂)
    (hg : ∀ x : F, g (algebraMap F E₀ x) = algebraMap F E₂ x)
    (he : ∀ x : K, g (e₀ (algebraMap K E x)) = algebraMap M E₂ (algebraMap K M x))
    (hb : Function.Bijective fun v : Fin D.d → E =>
      ∑ j, algebraMap M E₂ (D.basis j) * g (e₀ (v j)))
    (ρ : E₂ →+* E₂)
    (hρM : ∀ x : M, ρ (algebraMap M E₂ x) = algebraMap M E₂ (UniSquareData.frob F M x))
    (hρ : ρ^[foldedOrbitCount s (l + 1)] = id) (hρg : ∀ x, ρ (g x) = g x) {h : ℕ}
    (hh : 0 < h) (hdiv : D.size ∣ h) {p : ℕ} (hp : 0 < p)
    (S : Fin l → Matrix (Fin p) (Fin p) K)
    (hS : ∀ c ≤ s, ∀ C : Option (Fin l) → Matrix (Fin c) (Fin c) E,
      IsUnit (tensMat C (optLetter D.tuple)) → IsUnit (tensMat C (optLetter S))) {a : ℕ}
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) (Laur E)) (ha1 : 1 ≤ a) (ha : a ≤ s)
    (hA : IsUnit (genEval A h)) (ηr ηc : Fin a → Laur E) :
    let fG := outMat (genEval A h) (mapL foldedFractionConst ∘ ηr) (mapL foldedFractionConst ∘ ηc)
    let fT := outMat (tensMat A (optLetter D.tuple)) ηr ηc
    let fS := outMat (tensMat A (optLetter S)) ηr ηc
    IsUnit (tensMat A (optLetter D.tuple)) ∧ IsUnit (tensMat A (optLetter S)) ∧
      minOrd fG = minOrd fT ∧ minOrd fT = minOrd fS ∧
        (fG ≠ 0 → IsUnit (initMat fG) ∧ IsUnit (initMat fT) ∧ IsUnit (initMat fS)) :=
  preservation_outOrders_at hc (squareTest_uni_at D hs e₀ g hg he hb ρ hρM hρ hρg hh hdiv) hh
    hp S hS A ha1 ha hA ηr ηc

end Counting.Preserve
