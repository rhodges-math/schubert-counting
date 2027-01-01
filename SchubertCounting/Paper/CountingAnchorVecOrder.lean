module

public import SchubertCounting.Paper.CountingVectorBlocksRunCorrect
public import SchubertCounting.Paper.CountingVectorBlocksAnchor

/-!
# Corollary 6.13 for the pencil of Lemma 6.10

Corollary 6.13 (`VectorBlocks.productBlocksRawS_order`) is stated for pencils whose variables
are indexed by `Fin (m_F) ⊕ Fin (m_G)` with `m_F = G z`, `m_G = R z` read from the data `z`.
For the pencil of Lemma 6.10 the list lengths `ℓ(v)`, `ℓ(u)` equal the numbers read from the
input only up to equality, so we restate the corollary for list lengths given up to equality.

The rows `ρ_p` and columns `σ_a` of Lemma 6.10 are coordinate vectors (or zero), so the minimum
entry valuation of `ρ_p A(qZ)⁻¹ σ_a` is the minimum entry valuation of a block of `A(qZ)⁻¹`,
which Corollary 6.13 returns.

* `VectorBlocks.blocksOrder_of_eq`: Corollary 6.13 with `m_F`, `m_G` given up to equality.
* `VectorBlocks.answer_unpack`: decoding a packed minimum valuation.
* `AnchorBlock.qBlockMin`: `min_{b,c} ν([ρ_p A(qZ)⁻¹ σ_a]_{bc})`.
* `AnchorBlock.qBlockMin_eq_single`, `AnchorBlock.qBlockMin_eq_top`: it is the minimum entry
  valuation of the block of `A(qZ)⁻¹` in row `g_p` and column `g_a = T_a`, and `+∞` if `p`
  never holds an unknown.
-/

@[expose] public section

namespace Counting.VectorBlocks

open Complexity LinearProgramming AnchorBasis Finset VectorValuation ScalarBlocks FixedJoin
  CentralMultivar GaussSeries Matrix SkewFields OrderPrice

noncomputable section

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

/-- **Corollary 6.13 with the list lengths given up to equality**: the statement of
`productBlocksRawS_order` for `m_F = G z = g` and `m_G = R z = r`. -/
theorem blocksOrder_of_eq (z : List Bool) (hv : B.Valid z) {g r s h : ℕ} (hg : G z = g)
    (hr : R z = r) (hNPos : 0 < N z) (hsN : s ≤ N z) (hh : 0 < h)
    (hH : ProbePair.probePairH0 B hG hR hN z ∣ h)
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) (B.code.K z))
    (W : ℕ) (CX CY : List Bool) {σ : Type} [Fintype σ] [LinearOrder σ] [WellFoundedLT σ]
    (m : Fin g ⊕ Fin r → σ) {L : ℕ} {D Rb β : ℤ} (hD : 0 < D) (hR0 : 0 ≤ Rb)
    (hβ : β = 2 * (2 * (s * h * h : ℕ) * Rb) + 1) (V : σ → Lex (Fin L → ℚ))
    (hV : ∀ l, IntDigits D Rb (ofLex (V (m l)))) (a : σ → ℤ)
    (ha : ∀ x, (a x : ℚ) = pack L D β (V x))
    (hX : ∀ i : Fin g, wordInt (blockOf W CX i.val) = a (m (.inl i)))
    (hY : ∀ j : Fin r, wordInt (blockOf W CY j.val) = a (m (.inr j))) :
    let out := ProbePair.probePairBlocksRawS B hG hR hN z (productAffineCode B.code C) CX CY s W
    let U := ProbePair.probePairWidth B hG hN z W
    let K := TensorGenField (B.code.K z) (Fin g) (Fin r) h h
    (out[0]?.getD false = true ↔ IsUnit (qSquare (B.code.K z) h m C)) ∧
    ∀ (Q : (Matrix ((Fin s × Fin h) × Fin h) ((Fin s × Fin h) × Fin h) (Frac K σ))ˣ),
      Q.val = qSquare (B.code.K z) h m C → ∀ i j : Fin s,
        (answerOrder (blockAnswer U s out i j)).map (Int.cast : ℤ → ℚ) =
            (blockMinValue V (Q⁻¹).val i j).map (pack L D β) ∧
          ∀ γ : Lex (Fin L → ℚ), blockMinValue V (Q⁻¹).val i j = ↑γ →
            IntDigits D (2 * (s * h * h : ℕ) * Rb) (ofLex γ) := by
  subst hg hr
  exact productBlocksRawS_order B hG hR hN z hv hNPos hsN hh hH C W CX CY m hD hR0 hβ V hV a ha
    hX hY

/-- **Decoding a packed minimum valuation.** If an order `o` is the packed value `λ(b)` of a
minimum valuation `b` with `D b ∈ [-T, T]^L` when finite, then decoding `o` gives `b`, and a
finite `o = d` is the packed value of its decoding, whose digits lie in `[-T, T]`. -/
theorem answer_unpack {L : ℕ} {D T β : ℤ} (hD : 0 < D) (hT : 0 ≤ T) (hβ : β = 2 * T + 1)
    {o : WithTop ℤ} {b : WithTop (Lex (Fin L → ℚ))}
    (hmap : o.map (Int.cast : ℤ → ℚ) = b.map (pack L D β))
    (hdig : ∀ γ : Lex (Fin L → ℚ), b = ↑γ → IntDigits D T (ofLex γ)) :
    o.map (unpack L D β T) = b ∧ ∀ d : ℤ, o = ↑d →
      IntDigits D T (ofLex (unpack L D β T d)) ∧ (d : ℚ) = pack L D β (unpack L D β T d) := by
  cases b using WithTop.recTopCoe with
  | top =>
    have ho : o = ⊤ := by
      cases o using WithTop.recTopCoe with
      | top => rfl
      | coe e =>
        rw [WithTop.map_coe, WithTop.map_top] at hmap
        exact absurd hmap WithTop.coe_ne_top
    subst ho
    exact ⟨rfl, fun d hd => absurd hd WithTop.top_ne_coe⟩
  | coe γ =>
    obtain ⟨e, rfl⟩ : ∃ e : ℤ, o = ↑e := by
      cases o using WithTop.recTopCoe with
      | top =>
        rw [WithTop.map_top, WithTop.map_coe] at hmap
        exact absurd hmap.symm WithTop.coe_ne_top
      | coe e => exact ⟨e, rfl⟩
    rw [WithTop.map_coe, WithTop.map_coe, WithTop.coe_eq_coe] at hmap
    choose c hc hcT using hdig γ rfl
    have hu : unpack L D β T e = γ := unpack_pack hD hT hβ c hcT hc e hmap
    refine ⟨by rw [WithTop.map_coe, hu], fun d hd => ?_⟩
    rw [WithTop.coe_eq_coe] at hd
    subst hd
    rw [hu]
    exact ⟨hdig γ rfl, hmap⟩

end

end Counting.VectorBlocks

namespace Counting.AnchorBlock

open CentralMultivar GaussSeries Incidence Matrix SkewFields VectorValuation OrderPrice
  BruhatIntervals.TypeA AnchorColumn VectorBlocks

noncomputable section

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (K : Type) [Field K] {h : ℕ}

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "g" => paramCount α ζ
local notation "r" => paramCount α′ ζ
local notation "d" => numParams α α′ ζ
local notation "Sch" => schedule α α′ ζ
local notation "TF" => TensorGenField K (Fin g) (Fin r) h h
local notation "Ix" => ((Fin (blockSize u v w) × Fin h) × Fin h)
local notation "Ox" => ((Unit × Fin h) × Fin h)

/-- **The minimum entry valuation** `min_{b,c} ν([ρ_p P σ_a]_{bc})` for the Gauss valuation
`ν` with `ν(q_i) = W_i`. -/
def qBlockMin {N : ℕ} (W : Fin d → Lex (Fin N → ℚ)) (P : Matrix Ix Ix (Frac TF (Fin d)))
    (p : LowerPos n) (a : AllowedPos ζ) : WithTop (Lex (Fin N → ℚ)) :=
  Finset.univ.inf fun bc : Ox × Ox => fractionGaussValue (gaussCosts W)
    (qOutput K h (blockRow u v w K p) (blockColumn u v w K a) P bc.1 bc.2)

/-- **For `p` holding the final unknown `g_p`**, `min_{b,c} ν([ρ_p P σ_a]_{bc})` is the
minimum entry valuation of the block of `P` in row `g_p` and column `g_a = T_a`. -/
theorem qBlockMin_eq_single {N : ℕ} (W : Fin d → Lex (Fin N → ℚ))
    (P : Matrix Ix Ix (Frac TF (Fin d))) (p : LowerPos n) (a : AllowedPos ζ)
    (y : RowSquareIndex α α′ ζ)
    (hy : (updateSystem Sch (fun i => (allowedNumber ζ i).val)).ver (Sch).length
      ((lowerNumber n).symm p) = some y) :
    qBlockMin u v w K W P p a =
      blockMinValue W P ((rowIdx u v w).symm y) (anchorUnknownIdx u v w a) := by
  unfold qBlockMin
  rw [blockRow_eq_single u v w K p y hy, blockColumn_eq_single, qOutput_single]
  rfl

/-- **If `p` never holds an unknown**, `ρ_p = 0` and the minimum is `+∞`. -/
theorem qBlockMin_eq_top {N : ℕ} (W : Fin d → Lex (Fin N → ℚ))
    (P : Matrix Ix Ix (Frac TF (Fin d))) (p : LowerPos n) (a : AllowedPos ζ)
    (hy : (updateSystem Sch (fun i => (allowedNumber ζ i).val)).ver (Sch).length
      ((lowerNumber n).symm p) = none) :
    qBlockMin u v w K W P p a = ⊤ := by
  unfold qBlockMin
  rw [blockRow_eq_zero u v w K p hy]
  refine eq_top_iff.2 (Finset.le_inf fun bc _ => ?_)
  have h0 : qOutput K h (0 : Fin (blockSize u v w) → K) (blockColumn u v w K a) P bc.1 bc.2 =
      0 := by
    obtain ⟨⟨⟨⟨⟩, b₁⟩, a₁⟩, ⟨⟨⟨⟩, b₂⟩, a₂⟩⟩ := bc
    rw [blockOutput_apply]
    simp
  rw [h0, AddValuation.map_zero]

end

end Counting.AnchorBlock
