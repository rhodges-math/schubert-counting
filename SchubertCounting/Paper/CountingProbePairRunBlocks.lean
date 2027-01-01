module

public import SchubertCounting.Paper.CountingProbePairRunCore
public import SchubertCounting.Paper.CountingScalarBlocksLemma

/-!
# Theorem 6.12

Let `T_X`, `T_Y` be the tuples of Construction 7.36 for the inputs of (8.27), of sizes `h_X`,
`h_Y`, and let `h` be a positive multiple of `h_0 = h_X h_Y` (`probePairH0`). For a pencil `A` of
size `t ≤ s` and integer exponents `a` given by words of width `W`, the computation
`probePairBlocksRawS` tests whether `A(Z)` is invertible and, if so, returns
`min_{i,j} ord_π([A(π^{a₁}Z₁, …, π^{a_m}Z_m)⁻¹_{r,c}]_{ij})` for every pair of block indices
`(r, c)`, as words of width `U = W + 10b + 4` (`probePairWidth`). It runs in polynomial time
(`probePairBlocksRawS_FP`), and `h_0` is computed in polynomial time (`probePairH0_unary`).

* `probePairH0_pos`: `h_0 > 0`.
* `probePairBlocksRawS_correct`: **Theorem 6.12**.
* `probePairMinOrder_multiple`: the last assertion of **Theorem 6.12**.
-/

@[expose] public section

namespace Counting.ProbePair

open Complexity FPLinearAlgebra LinearProgramming Matrix SkewFields FixedJoin ScalarBlocks BitStep

noncomputable section

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

/-- **`h_0` is positive.** -/
theorem probePairH0_pos (z : List Bool) : 0 < probePairH0 B hG hR hN z :=
  Nat.mul_pos (tupleSize_pos _ z) (tupleSize_pos _ z)

/-- **Theorem 6.12.** Let `z` give the field `K`, `m_F = G z`, `m_G = R z` and `s = N z ≥ 1`,
let `h` be a positive multiple of `h_0`, and let `A` be a pencil of size `t ≤ s` with
coefficients `C`, with exponents `a` read from the words `CX`, `CY` of width `W`. Then the first
bit of `probePairBlocksRawS` says whether `A(Z)` is invertible, which holds exactly when `A(Z)`
at `a = 0` is invertible. If it is, the stored answer for each pair of block indices `(r, c)` is
`min_{i,j} ord_π([A(π^a Z)⁻¹_{r,c}]_{ij})`, a value whose finite values fit the word width
`U = probePairWidth`. -/
theorem probePairBlocksRawS_correct (z : List Bool) (hv : B.Valid z) {s h : ℕ}
    (hNPos : 0 < N z) (hsN : s ≤ N z) (hh : 0 < h) (hH : probePairH0 B hG hR hN z ∣ h)
    (C : Option (Fin (G z) ⊕ Fin (R z)) → Matrix (Fin s) (Fin s) (B.code.K z))
    (W : ℕ) (CX CY : List Bool) :
    let a := Sum.elim (fun i : Fin (G z) => wordInt (blockOf W CX i.val))
      (fun j : Fin (R z) => wordInt (blockOf W CY j.val))
    let out := probePairBlocksRawS B hG hR hN z (productAffineCode B.code C) CX CY s W
    let U := probePairWidth B hG hN z W
    let O := scalarOrdinarySquare C a h h
    let K := TensorGenField (B.code.K z) (Fin (G z)) (Fin (R z)) h h
    (out[0]?.getD false = true ↔ IsUnit O) ∧
    (IsUnit O ↔ IsUnit (scalarOrdinarySquare C 0 h h)) ∧
    ∀ (A : (Matrix ((Fin s × Fin h) × Fin h) ((Fin s × Fin h) × Fin h) (Laur K))ˣ),
      A.val = O → ∀ r c : Fin s,
        blockAnswer U s out r c = productScalarRowCode U (some (blockMinOrder (A⁻¹).val r c)) ∧
          ∀ d : ℤ, blockMinOrder (A⁻¹).val r c = ↑d → Fits U d := by
  intro a out U O K
  obtain ⟨i1, F₁, L₁, M₁, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, UX, hpX,
    hsX, hcX⟩ := codeSX_spec B hG hN z hv hNPos
  have hbud : 2 * probePairBudget B hG hN z = 2 * budget UX := by
    simp only [probePairBudget, sizeP, budget, probeSize, hsX]
  have hbpos : 0 < 2 * budget UX :=
    Nat.mul_pos two_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hpX) hNPos)
  obtain ⟨i1', F₂, L₂, M₂, j2, j3, j4, j5, j6, j7, j8, j9, j10, j11, j12, j13, j14, UY, hpY,
    hsY, hcY⟩ := codeSY_spec B hG hR hN z hv (2 * budget UX) hbud hbpos
  obtain rfl : i1' = i1 := Subsingleton.elim _ _
  have hdiv : pairH0 UX UY ∣ h := by
    rw [pairH0, hsX, hsY]
    exact hH
  let SX := tupleCast hsX (probeTuple UX.tuple ⟨0, hpX⟩)
  let SY := tupleCast hsY (probeTuple UY.tuple ⟨0, hpY⟩)
  have hSX : codeSX B hG hN z = FPNormRank.subCode B.code z (G z) (sizeP B hG hN z) SX :=
    hcX.trans (subCode_tupleCast B.code z hsX _).symm
  have hSY : codeSY B hG hR hN z = FPNormRank.subCode B.code z (R z) (sizeQ B hG hR hN z) SY :=
    hcY.trans (subCode_tupleCast B.code z hsY _).symm
  have hspec := probePairBlocksRawS_spec B hG hR hN z (W := W) C SX SY hSX hSY CX CY
  have ha : ∀ l, |runCosts (mF := G z) (mG := R z) (costsOf CX W) (costsOf CY W) l| <
      (2 : ℤ) ^ W := by
    intro l
    rcases l with i | j
    · exact (abs_wordInt_lt _).trans_le (by rw [length_blockOf])
    · exact (abs_wordInt_lt _).trans_le (by rw [length_blockOf])
  have hcore := answer_core UX UY hh hdiv hsN C hsX hsY SX SY (tupleCast_heq hsX _)
    (tupleCast_heq hsY _) W (costsOf CX W) (costsOf CY W) ha
  have haE : runCosts (mF := G z) (mG := R z) (costsOf CX W) (costsOf CY W) = a := rfl
  rw [haE] at hcore
  obtain ⟨hs1, hs2⟩ := hspec
  refine ⟨hs1.trans hcore.1.symm, isUnit_scalarOrdinarySquare_cost_iff C a, fun A hA r c => ?_⟩
  have hU : IsUnit (initMat C SX SY) := hcore.1.mp (show IsUnit O from hA ▸ A.isUnit)
  obtain ⟨he, hf⟩ := hs2 hU r c
  have hans := hcore.2 hU r c
  have hinv : (A⁻¹).val = Ring.inverse O := by
    rw [← hA, Ring.inverse_unit]
  rw [hinv, ← hans]
  exact ⟨he, hf⟩

/-- **The multiple of `h₀` does not matter** (Theorem 6.12): for positive multiples `h`, `h'` of
`h₀`, `A(π^a Z)` is invertible at size `h` exactly when it is at size `h'`, and then every block of
the inverse has the same minimum entry order at both sizes. -/
theorem probePairMinOrder_multiple (z : List Bool) (hv : B.Valid z) {s h h' : ℕ}
    (hNPos : 0 < N z) (hsN : s ≤ N z) (hh : 0 < h) (hh' : 0 < h')
    (hH : probePairH0 B hG hR hN z ∣ h) (hH' : probePairH0 B hG hR hN z ∣ h')
    (C : Option (Fin (G z) ⊕ Fin (R z)) → Matrix (Fin s) (Fin s) (B.code.K z))
    (a : Fin (G z) ⊕ Fin (R z) → ℤ) :
    (IsUnit (scalarOrdinarySquare C a h h) ↔ IsUnit (scalarOrdinarySquare C a h' h')) ∧
    ∀ (A : (Matrix ((Fin s × Fin h) × Fin h) ((Fin s × Fin h) × Fin h)
        (Laur (TensorGenField (B.code.K z) (Fin (G z)) (Fin (R z)) h h)))ˣ)
      (A' : (Matrix ((Fin s × Fin h') × Fin h') ((Fin s × Fin h') × Fin h')
        (Laur (TensorGenField (B.code.K z) (Fin (G z)) (Fin (R z)) h' h')))ˣ),
      A.val = scalarOrdinarySquare C a h h → A'.val = scalarOrdinarySquare C a h' h' →
        ∀ r c : Fin s, blockMinOrder (A⁻¹).val r c = blockMinOrder (A'⁻¹).val r c := by
  obtain ⟨W, CX, CY, hc⟩ := exists_costWords z a
  obtain ⟨h1, -, h3⟩ := probePairBlocksRawS_correct B hG hR hN z hv hNPos hsN hh hH C W CX CY
  obtain ⟨h1', -, h3'⟩ := probePairBlocksRawS_correct B hG hR hN z hv hNPos hsN hh' hH' C W CX CY
  rw [hc] at h1 h3 h1' h3'
  refine ⟨h1.symm.trans h1', fun A A' hA hA' r c => ?_⟩
  obtain ⟨he, hf⟩ := h3 A hA r c
  obtain ⟨he', hf'⟩ := h3' A' hA' r c
  exact rowCode_inj hf hf' (he.symm.trans he')

end

end Counting.ProbePair
