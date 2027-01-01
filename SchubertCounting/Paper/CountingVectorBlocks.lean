module

public import SchubertCounting.Paper.CountingVectorValuationCorollary
public import SchubertCounting.Paper.CountingScalarBlocks

/-!
# Corollary 6.13: vector valuations of all blocks

Let `ν` be the Gauss valuation with `ν(q_i) = W_i ∈ ℚ^k`, with `DW_i ∈ [-R, R]^k`, put
`B = sh²`, `T = 2BR`, `β = 2T + 1`, and let the exponents be `a_i = λ(W_i)`. For every pair of
block indices `(r, c)`, the order `min_{i,j} ord_π([A(π^a Z)⁻¹_{r,c}]_{ij})` of Theorem 6.12 is
`λ(min_{i,j} ν([A(qZ)⁻¹_{r,c}]_{ij}))`, and decoding it gives the minimum valuation, with `+∞`
for a zero block. The same exponents serve all `t²` blocks.

* `qOutput_single`: `(u ⊗ Id) P (v ⊗ Id) = P_{r,c}` over `K(𝐗,𝐘)(q)`.
* `vectorBlock_order`: the identity `ord = λ(ν_min)` for the block `(r, c)`.
* `decode_vectorBlock`: decoding the order gives `min_{i,j} ν([A(qZ)⁻¹_{r,c}]_{ij})`.
-/

@[expose] public section

namespace Counting.VectorBlocks

open CentralMultivar GaussSeries Matrix MvPolynomial SkewFields OrderPrice VectorValuation
  ScalarBlocks FixedJoin LinearProgramming

noncomputable section

variable {k : Type} [Field k] {g r h : ℕ} {σ : Type} [Fintype σ] [LinearOrder σ]
  {m : Fin g ⊕ Fin r → σ} {s N : ℕ}

local notation "TF" => TensorGenField k (Fin g) (Fin r) h h
local notation "Ix" => ((Fin s × Fin h) × Fin h)
local notation "Ox" => ((Unit × Fin h) × Fin h)

omit [LinearOrder σ] in
/-- **The coordinate row and column select a block** over `K(𝐗,𝐘)(q)`: for the `r`th
coordinate row `u` and the `c`th coordinate column `v`, `u P v = P_{r,c}`. -/
theorem qOutput_single (P : Matrix Ix Ix (Frac TF σ)) (i j : Fin s) :
    qOutput k h (Pi.single i 1) (Pi.single j 1) P = invBlock P i j := by
  ext x y
  simp only [qOutput, Matrix.mul_apply, rankKronR, replicateRow_apply, replicateCol_apply,
    Function.comp_apply, Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite, mul_zero,
    Pi.single_apply]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', invBlock, eq_comm]

/-- The minimum Gauss valuation `min_{i,j} ν([P_{r,c}]_{ij})` of the block `P_{r,c}`. -/
def blockMinValue [WellFoundedLT σ] (W : σ → Lex (Fin N → ℚ)) (P : Matrix Ix Ix (Frac TF σ))
    (i j : Fin s) : WithTop (Lex (Fin N → ℚ)) :=
  Finset.univ.inf fun xy : Ox × Ox => fractionGaussValue (gaussCosts W) (invBlock P i j xy.1 xy.2)

variable [WellFoundedLT σ]

/-- **Corollary 6.13 for the block `(i, j)`.** Let `DW(q_{m(l)}) ∈ [-R, R]^N`, `β = 2T + 1` with
`T = 2BR`, `B = sh²`, and let `a = λ ∘ W`. If `A(π^a Z)` and `A(qZ)` are invertible, then
`min ord_π([A(π^a Z)⁻¹_{i,j}]) = λ(min ν([A(qZ)⁻¹_{i,j}]))`, and a finite minimum valuation `γ`
satisfies `Dγ ∈ [-T, T]^N`. -/
theorem vectorBlock_order (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k)
    {D R β : ℤ} (hD : 0 < D) (hR : 0 ≤ R) (hβ : β = 2 * (2 * (s * h * h : ℕ) * R) + 1)
    (W : σ → Lex (Fin N → ℚ)) (hW : ∀ l, IntDigits D R (ofLex (W (m l)))) (a : σ → ℤ)
    (ha : ∀ x, (a x : ℚ) = pack N D β (W x)) (A : (Matrix Ix Ix (Laur TF))ˣ)
    (hA : A.val = FixedJoin.scalarOrdinarySquare C (a ∘ m) h h)
    (Q : (Matrix Ix Ix (Frac TF σ))ˣ) (hQ : Q.val = qSquare k h m C) (i j : Fin s) :
    (blockMinOrder (A⁻¹).val i j).map (Int.cast : ℤ → ℚ) =
        (blockMinValue W (Q⁻¹).val i j).map (pack N D β) ∧
      ∀ γ : Lex (Fin N → ℚ), blockMinValue W (Q⁻¹).val i j = ↑γ →
        IntDigits D (2 * (s * h * h : ℕ) * R) (ofLex γ) := by
  have h := vectorValuation_order C hD hR hβ W hW a ha A hA Q hQ (Pi.single i 1) (Pi.single j 1)
  simp only [comp_single, scalarTensorOutput_single, qOutput_single] at h
  exact h

/-- **Decoding the order of the block `(i, j)`** gives `min_{x,y} ν([A(qZ)⁻¹_{i,j}]_{xy})`, with
`+∞` for a zero block. -/
theorem decode_vectorBlock (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k)
    {D R β : ℤ} (hD : 0 < D) (hR : 0 ≤ R) (hβ : β = 2 * (2 * (s * h * h : ℕ) * R) + 1)
    (W : σ → Lex (Fin N → ℚ)) (hW : ∀ l, IntDigits D R (ofLex (W (m l)))) (a : σ → ℤ)
    (ha : ∀ x, (a x : ℚ) = pack N D β (W x)) (A : (Matrix Ix Ix (Laur TF))ˣ)
    (hA : A.val = FixedJoin.scalarOrdinarySquare C (a ∘ m) h h)
    (Q : (Matrix Ix Ix (Frac TF σ))ˣ) (hQ : Q.val = qSquare k h m C) (i j : Fin s) :
    (blockMinOrder (A⁻¹).val i j).map (unpack N D β (2 * (s * h * h : ℕ) * R)) =
      blockMinValue W (Q⁻¹).val i j := by
  obtain ⟨hmap, hdig⟩ := vectorBlock_order C hD hR hβ W hW a ha A hA Q hQ i j
  cases hν : blockMinValue W (Q⁻¹).val i j using WithTop.recTopCoe with
  | top =>
    rw [hν, WithTop.map_top] at hmap
    cases ho : blockMinOrder (A⁻¹).val i j using WithTop.recTopCoe with
    | top => rfl
    | coe o =>
      rw [ho, WithTop.map_coe] at hmap
      exact absurd hmap WithTop.coe_ne_top
  | coe γ =>
    rw [hν, WithTop.map_coe] at hmap
    cases ho : blockMinOrder (A⁻¹).val i j using WithTop.recTopCoe with
    | top =>
      rw [ho, WithTop.map_top] at hmap
      exact absurd hmap.symm WithTop.coe_ne_top
    | coe o =>
      rw [ho, WithTop.map_coe, WithTop.coe_eq_coe] at hmap
      rw [WithTop.map_coe, WithTop.coe_eq_coe]
      choose c hc hcT using hdig γ hν
      exact unpack_pack hD (by positivity) hβ c hcT hc o hmap

end

end Counting.VectorBlocks
