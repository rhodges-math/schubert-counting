module

public import SchubertCounting.Paper.CountingVectorBlocks
public import SchubertCounting.Paper.CountingProbePairRunBlocks

/-!
# Corollary 6.13 from the answers of Theorem 6.12

Apply the procedure of Theorem 6.12 with the exponents `a_i = λ(ν(q_i))`. Its first bit says
whether `A(qZ)` is invertible, and decoding its stored answer for a pair of block indices `(i, j)`
gives the minimum entry valuation `min_{x,y} ν([A(qZ)⁻¹_{i,j}]_{xy})`, with `+∞` for a zero block.
The same exponents serve all `t²` blocks.

* `answerOrder`: the order stored in an answer of Theorem 6.12.
* `productBlocksRawS_vector`: **Corollary 6.13**.
-/

@[expose] public section

namespace Counting.VectorBlocks

open Complexity CentralMultivar GaussSeries Matrix SkewFields OrderPrice VectorValuation
  ScalarBlocks FixedJoin LinearProgramming

noncomputable section

/-- **The order stored in an answer** of Theorem 6.12: `+∞` when the flag is unset, the signed
word otherwise. -/
def answerOrder (x : List Bool) : WithTop ℤ :=
  if x[1]?.getD false = true then ((wordInt (x.drop 2) : ℤ) : WithTop ℤ) else ⊤

/-- An answer that fits the word width stores its order. -/
theorem answerOrder_rowCode {U : ℕ} {o : WithTop ℤ} (ho : ∀ d : ℤ, o = ↑d → Fits U d) :
    answerOrder (productScalarRowCode U (some o)) = o := by
  have hf := rowCode_flag U o
  unfold answerOrder
  cases o using WithTop.recTopCoe with
  | top => rw [ite_eq_right (fun h => hf.mp h rfl)]
  | coe d => rw [ite_eq_left (hf.mpr WithTop.coe_ne_top), rowCode_word U (ho d rfl)]

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

/-- **Corollary 6.13.** Let `h₀ ∣ h`, `h > 0`, where `h₀ = h_X h_Y` is the size of Theorem 6.12
for the tuples of Construction 7.36 for the inputs of (8.27), let `ν` be the Gauss valuation with
`ν(q_i) = V_i`, `DV_i ∈ [-Rb, Rb]^L`, `β = 2T + 1` with `T = 2B·Rb`, `B = sh²`, and let the words
`CX`, `CY` hold the exponents `a_i = λ(V_i)`. Then the first bit of the answers of Theorem 6.12
(`probePairBlocksRawS`) says whether
`A(qZ)` is invertible, and, if it is, decoding the stored answer for each pair of block
indices `(i, j)` gives `min_{x,y} ν([A(qZ)⁻¹_{i,j}]_{xy})`, with `+∞` for a zero block. -/
theorem productBlocksRawS_vector (z : List Bool) (hv : B.Valid z) {s h : ℕ}
    (hNPos : 0 < N z) (hsN : s ≤ N z) (hh : 0 < h) (hH : ProbePair.probePairH0 B hG hR hN z ∣ h)
    (C : Option (Fin (G z) ⊕ Fin (R z)) → Matrix (Fin s) (Fin s) (B.code.K z))
    (W : ℕ) (CX CY : List Bool) {σ : Type} [Fintype σ] [LinearOrder σ] [WellFoundedLT σ]
    (m : Fin (G z) ⊕ Fin (R z) → σ) {L : ℕ} {D Rb β : ℤ} (hD : 0 < D) (hR0 : 0 ≤ Rb)
    (hβ : β = 2 * (2 * (s * h * h : ℕ) * Rb) + 1) (V : σ → Lex (Fin L → ℚ))
    (hV : ∀ l, IntDigits D Rb (ofLex (V (m l)))) (a : σ → ℤ)
    (ha : ∀ x, (a x : ℚ) = pack L D β (V x))
    (hX : ∀ i : Fin (G z), wordInt (blockOf W CX i.val) = a (m (.inl i)))
    (hY : ∀ j : Fin (R z), wordInt (blockOf W CY j.val) = a (m (.inr j))) :
    let out := ProbePair.probePairBlocksRawS B hG hR hN z (productAffineCode B.code C) CX CY s W
    let U := ProbePair.probePairWidth B hG hN z W
    let K := TensorGenField (B.code.K z) (Fin (G z)) (Fin (R z)) h h
    (out[0]?.getD false = true ↔ IsUnit (qSquare (B.code.K z) h m C)) ∧
    ∀ (Q : (Matrix ((Fin s × Fin h) × Fin h) ((Fin s × Fin h) × Fin h) (Frac K σ))ˣ),
      Q.val = qSquare (B.code.K z) h m C → ∀ i j : Fin s,
        (answerOrder (blockAnswer U s out i j)).map (unpack L D β (2 * (s * h * h : ℕ) * Rb)) =
          blockMinValue V (Q⁻¹).val i j := by
  intro out U K
  have hc : Sum.elim (fun i : Fin (G z) => wordInt (blockOf W CX i.val))
      (fun j : Fin (R z) => wordInt (blockOf W CY j.val)) = a ∘ m := by
    funext l
    rcases l with i | j
    · exact hX i
    · exact hY j
  obtain ⟨h1, -, h3⟩ :=
    ProbePair.probePairBlocksRawS_correct B hG hR hN z hv hNPos hsN hh hH C W CX CY
  rw [hc] at h1 h3
  have hq := isUnit_scalarOrdinarySquare_iff (B.code.K z) h m C a
  refine ⟨h1.trans hq, fun Q hQ i j => ?_⟩
  have hU : IsUnit (scalarOrdinarySquare C (a ∘ m) h h) := hq.mpr (hQ ▸ Q.isUnit)
  obtain ⟨he, hf⟩ := h3 hU.unit hU.unit_spec i j
  rw [he, answerOrder_rowCode hf]
  exact decode_vectorBlock C hD hR0 hβ V hV a ha hU.unit hU.unit_spec Q hQ i j

end

end Counting.VectorBlocks
