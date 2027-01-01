module

public import SchubertCounting.Paper.CountingAnchorBasisCode
public import SchubertCounting.Paper.CountingPrimeCostDigit
public import SchubertCounting.Paper.CountingAnchorPencilCode

/-!
# The scaled values of a label for a given basis, in polynomial time

On the input `z = ⟨⟨triple, label⟩, code of ω⟩` we compute `Q_{ω,L}` by exact rational
elimination (2.37): with `c` the product of the denominators of the coordinates of `ω` and
`δ = |det 𝓔|`, the integer vectors `c ω_e` and the integer matrix `δ 𝓔⁻¹` (read from the label
as in `PrimeChart.scaledInvRead`) give the integer digits of `D W_i = Σ_k (δ 𝓔⁻¹)_{ik}
(c ω_{e_k} - c ω_{j(e_k)})` and of `D ω_e = δ c ω_e`, for `D = δ c`.

* `labelIn`, `basisIn`: the triple and label in the format of the label readers, and the code
  of the basis.
* `denProd`: the common denominator `c`.
* `scaledCoord`: the coordinates of `c ω_e`.
* `valueDigit`, `coordDigit`: the digits of `D W_i` and of `D ω_e`.
* `digitWidth`: a bound `B` with all these digits in `[-2^B, 2^B]`.
* `valueDigit_wordFn`, `coordDigit_wordFn`: they are computed in polynomial time.
-/

@[expose] public section

namespace Counting.AnchorBasis

open Complexity LinearProgramming PrimeChart Finset VecVer

/-- The triple and the label, in the input format of the label readers. -/
def labelIn (z : List Bool) : List Bool := AnchorPencil.primeOf (pairFst z)

/-- The code of the basis. -/
def basisIn (z : List Bool) : List Bool := pairSnd z

/-- The number `N` of lower positions read from the triple. -/
noncomputable def numCoord (z : List Bool) : ℕ := numLower (nOf (labelIn z))

/-- **The common denominator** `c`: the product of the denominators read from the code. -/
noncomputable def denProd (z : List Bool) : ℤ :=
  ∏ k ∈ range (numCoord z * numCoord z), codeEntry (basisIn z) (2 * k + 1)

/-- **The coordinate `t` of `c ω_e`**: the numerator times the other denominators. -/
noncomputable def scaledCoord (z : List Bool) (e t : ℕ) : ℤ :=
  codeEntry (basisIn z) (2 * (e * numCoord z + t)) *
    ∏ k ∈ range (numCoord z * numCoord z),
      if k = e * numCoord z + t then 1 else codeEntry (basisIn z) (2 * k + 1)

/-- **The digit `t` of `D W_i`**: row `i` of `δ 𝓔⁻¹` applied to the anchor differences of
`c ω`. -/
noncomputable def valueDigit (z : List Bool) (i t : ℕ) : ℤ :=
  ∑ k ∈ range (expSize (labelIn z)), scaledInvRead (labelIn z) i k *
    (scaledCoord z (nonAnchorPos (labelIn z) k) t -
      scaledCoord z (ancOf (labelIn z) (nonAnchorPos (labelIn z) k)) t)

/-- **The digit `t` of `D ω_e`**. -/
noncomputable def coordDigit (z : List Bool) (e t : ℕ) : ℤ :=
  weightRead (labelIn z) * scaledCoord z e t

/-- The digit bound `B`: the digits of `D W_i` and `D ω_e` lie in `[-2^B, 2^B]`. -/
noncomputable def digitWidth (z : List Bool) : ℕ :=
  expSize (labelIn z) + scaledInvWidth (labelIn z) + 1 +
    codeWidth (basisIn z) * (numCoord z * numCoord z + 1)

/-! ### Polynomial time -/

/-- The code of the triple and the label is read in polynomial time. -/
theorem labelIn_mem_FP : labelIn ∈ FP := mem_FP_comp pairFst_mem_FP AnchorPencil.primeOf_mem_FP

/-- The code of the basis is read in polynomial time. -/
theorem basisIn_mem_FP : basisIn ∈ FP := pairSnd_mem_FP

variable {Z : List Bool → List Bool} {W I T : List Bool → ℕ}

/-- The number `N` of coordinates is a unary function. -/
theorem numCoord_unary (hZ : Z ∈ FP) : UnaryFn fun q => numCoord (Z q) :=
  numLower_unary (nOf_unary (mem_FP_comp (g := labelIn) hZ labelIn_mem_FP))

/-- The digit width is a unary function. -/
theorem digitWidth_unary (hZ : Z ∈ FP) : UnaryFn fun q => digitWidth (Z q) := by
  have hY := mem_FP_comp (g := labelIn) hZ labelIn_mem_FP
  have hN := numCoord_unary hZ
  exact (((expSize_unary hY).add (scaledInvWidth_unary hY)).add (UnaryFn.const 1)).add
    ((codeWidth_unary (mem_FP_comp (g := basisIn) hZ basisIn_mem_FP)).mul
      ((hN.mul hN).add (UnaryFn.const 1)))

/-- The digit bound holds the width of the code and the width of the scaled inverse. -/
theorem le_digitWidth (z : List Bool) :
    codeWidth (basisIn z) ≤ digitWidth z ∧ scaledInvWidth (labelIn z) ≤ digitWidth z := by
  constructor
  · unfold digitWidth
    nlinarith [Nat.zero_le (numCoord z * numCoord z)]
  · unfold digitWidth
    omega

/-- A word family that fits a narrower width is a word family at a wider width. -/
theorem wordFn_widen {V : List Bool → ℕ} {f : List Bool → ℤ} (hW : UnaryFn W)
    (hf : WordFn V f) (hfit : ∀ q, Fits (V q) (f q)) (hle : ∀ q, V q ≤ W q) : WordFn W f :=
  (Ellipsoid.WordFn.wordInt hW hf (fun q => by rw [length_word]; exact hle q)).of_eq
    fun q => wordInt_word (hfit q)

variable (hW : UnaryFn W) (hZ : Z ∈ FP) (hle : ∀ q, digitWidth (Z q) ≤ W q)
include hW hZ hle

/-- The integers of the code of the basis are words at every width holding the digit
width. -/
theorem codeEntry_at_wordFn (hI : UnaryFn I) :
    WordFn W fun q => codeEntry (basisIn (Z q)) (I q) :=
  codeEntry_wordFn hW (mem_FP_comp (g := basisIn) hZ basisIn_mem_FP) hI
    fun q => (le_digitWidth (Z q)).1.trans (hle q)

/-- The integer coordinates `c ω_{e,t}` are words. -/
theorem scaledCoord_wordFn (hE : UnaryFn I) (hT : UnaryFn T) :
    WordFn W fun q => scaledCoord (Z q) (I q) (T q) := by
  have hN := numCoord_unary hZ
  have hK := (hE.mul hN).add hT
  have h0 := codeEntry_at_wordFn hW hZ hle ((UnaryFn.const 2).mul hK)
  have hc := codeEntry_at_wordFn hW.lift (fst_comp hZ) (fun q => hle (pairFst q))
    (((UnaryFn.const 2).mul UnaryFn.index).add (UnaryFn.const 1))
  have hf := WordFn.ite (FPPred.eq UnaryFn.index hK.lift) (WordFn.const hW.lift 1) hc
  unfold scaledCoord
  exact h0.mul (WordFn.prod hW (hN.mul hN) hf)

/-- **The digits of `D W_i` are computed in polynomial time.** -/
theorem valueDigit_wordFn (hI : UnaryFn I) (hT : UnaryFn T) :
    WordFn W fun q => valueDigit (Z q) (I q) (T q) := by
  have hY := mem_FP_comp (g := labelIn) hZ labelIn_mem_FP
  have hY' := fst_comp hY
  have hE := nonAnchorPos_ufam.at hY' UnaryFn.index
  have hA := ancOf_ufam.at hY' hE
  have hS := wordFn_widen hW.lift (scaledInvRead_wordFn hY' hI.lift UnaryFn.index)
    (fun q => scaledInvRead_fits _ _ _) (fun q => (le_digitWidth (Z (pairFst q))).2.trans
      (hle (pairFst q)))
  have h1 := scaledCoord_wordFn hW.lift (fst_comp hZ) (fun q => hle (pairFst q)) hE hT.lift
  have h2 := scaledCoord_wordFn hW.lift (fst_comp hZ) (fun q => hle (pairFst q)) hA hT.lift
  unfold valueDigit
  exact WordFn.sum hW (expSize_unary hY) (hS.mul (h1.sub h2))

/-- **The digits of `D ω_e` are computed in polynomial time.** -/
theorem coordDigit_wordFn (hE : UnaryFn I) (hT : UnaryFn T) :
    WordFn W fun q => coordDigit (Z q) (I q) (T q) := by
  have hY := mem_FP_comp (g := labelIn) hZ labelIn_mem_FP
  have hw := wordFn_widen hW (weightRead_wordFn.comp hY) (fun q => weightRead_fits _)
    fun q => (le_digitWidth (Z q)).2.trans (hle q)
  unfold coordDigit
  exact hw.mul (scaledCoord_wordFn hW hZ hle hE hT)

end Counting.AnchorBasis
