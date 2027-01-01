module

public import SchubertCounting.Paper.CountingVectorBlocksRunCorrect
public import SchubertCounting.Paper.CountingVectorBlocksRunFP
public import SchubertCounting.Paper.CountingVectorBlocksClaims

/-!
# Corollary 6.13 on its own input

Let `K` be given by the multiplication table of a basis over `𝔽₂` and `m_F, m_G, s` in unary
(the data `z` of Theorem 6.12), and put `m = m_F + m_G`. The matrix size `h = h_0 = h_X h_Y` of
Theorem 6.12 is computed from these data alone, in polynomial time and with polynomially bounded
value (`vbH`, `probePairH0_unary`, `probePairH0_pos`). Given in addition a pencil `A` of size
`t ≤ s`, `k` in unary and the rational coordinates of `ν(q_1), …, ν(q_m) ∈ ℚ^k` in binary,
the procedure `vectorBlocksRaw` tests whether `A(qZ)` is invertible and computes
`min_{i,j} ν([A(qZ)⁻¹_{r,c}]_{ij})` for all block indices `(r, c)` (`vectorBlocksRaw_correct`),
in time polynomial in the total input length (`vectorBlocksRaw_FP`).

* `vbH_computable`: the matrix size.
* `vectorBlocksRaw_correct`: **Corollary 6.13**.
-/

@[expose] public section

namespace Counting.VectorBlocks

open Complexity LinearProgramming AnchorBasis Finset VectorValuation ScalarBlocks FixedJoin
  CentralMultivar GaussSeries Matrix SkewFields OrderPrice

noncomputable section

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

/-- **The matrix size of Corollary 6.13** is computed from `K, m_F, m_G, s` alone: `h = h_0` is
positive, and both its value and the time to compute it are polynomially bounded. -/
theorem vbH_computable : UnaryFn (vbH B hG hR hN) ∧ ∀ z, 0 < vbH B hG hR hN z :=
  ⟨ProbePair.probePairH0_unary B hG hR hN, ProbePair.probePairH0_pos B hG hR hN⟩

/-- **Corollary 6.13.** Let `z` give `K`, `m_F = G z`, `m_G = R z` and `s = N z ≥ 1`, and let
`h = h_0 = h_X h_Y` of Theorem 6.12 (`vbH`). Let `A` be a pencil of size `t ≤ s` with
coefficients `C`, let `k ≥ 1` and let `ν` be the Gauss valuation on `K(𝐗,𝐘)(q)`, trivial on
`K(𝐗,𝐘)`, with `ν(q_i) = ν_i ∈ ℚ^k`, given by the binary code `ratCode ν`. Then the first bit of
the output of `vectorBlocksRaw` says whether `A(qZ)` is invertible and, if it is, for every pair
of block indices `(r, c)` the value read from the output is `min_{i,j} ν([A(qZ)⁻¹_{r,c}]_{ij})`,
with `+∞` for a zero block. -/
theorem vectorBlocksRaw_correct (z : List Bool) (hv : B.Valid z) {t : ℕ} (hNPos : 0 < N z)
    (htN : t ≤ N z) (C : Option (Fin (G z) ⊕ Fin (R z)) → Matrix (Fin t) (Fin t) (B.code.K z))
    (k : ℕ) (ν : Fin (G z + R z) → Fin k → ℚ) :
    let h := vbH B hG hR hN z
    let out := vectorBlocksRaw B hG hR hN z (productAffineCode B.code C) (ratCode ν) t k
    let K := TensorGenField (B.code.K z) (Fin (G z)) (Fin (R z)) h h
    (out[0]?.getD false = true ↔ IsUnit (qSquare (B.code.K z) h finSumFinEquiv C)) ∧
    ∀ Q : (Matrix ((Fin t × Fin h) × Fin h) ((Fin t × Fin h) × Fin h)
        (Frac K (Fin (G z + R z))))ˣ,
      Q.val = qSquare (B.code.K z) h finSumFinEquiv C → ∀ r c : Fin t,
        blockValue t k out r c = blockMinValue (fun x => toLex (ν x)) (Q⁻¹).val r c := by
  intro h out K
  set V := ratCode ν
  set n := vbCount (G := G) (R := R) z k
  set Wd := vbW B hG hR hN z V t k
  set Wo := vbOutW B hG hR hN z V t k
  let a : Fin (G z + R z) → ℤ := fun x => vbA B hG hR hN z V t k x.val
  have hX (i : Fin (G z)) : wordInt (blockOf Wd (vbCX B hG hR hN z V t k) i.val) =
      a (finSumFinEquiv (.inl i)) := by
    rw [vbCX, blockOf_flatMap (fun _ => length_word _ _) _ _ i.isLt]
    refine (wordInt_word (fits_vbExp V n k (vbDeg B hG hR hN z t) i.val)).trans ?_
    simp [a, vbA, n]
  have hY (j : Fin (R z)) : wordInt (blockOf Wd (vbCY B hG hR hN z V t k) j.val) =
      a (finSumFinEquiv (.inr j)) := by
    rw [vbCY, blockOf_flatMap (fun _ => length_word _ _) _ _ j.isLt]
    refine (wordInt_word (fits_vbExp V n k (vbDeg B hG hR hN z t) (G z + j.val))).trans ?_
    simp [a, vbA, n]
  have ha (x : Fin (G z + R z)) : (a x : ℚ) =
      pack k (vbDen V n) (vbBeta B hG hR hN z V t k) (toLex (ν x)) :=
    vbExp_pack ν (vbDeg B hG hR hN z t) x
  have hV (l : Fin (G z) ⊕ Fin (R z)) :
      IntDigits (vbDen V n) (vbBound V n) (ofLex (toLex (ν (finSumFinEquiv l)))) :=
    intDigits_vbNum ν _
  have hR0 : (0 : ℤ) ≤ vbBound V n := by unfold vbBound; positivity
  obtain ⟨h1, h2⟩ := productBlocksRawS_order B hG hR hN z hv hNPos htN
    (ProbePair.probePairH0_pos B hG hR hN z) dvd_rfl C Wd (vbCX B hG hR hN z V t k)
    (vbCY B hG hR hN z V t k) finSumFinEquiv (vbDen_pos ν) hR0 rfl (fun x => toLex (ν x))
    hV a ha hX hY
  refine ⟨h1, fun Q hQ r c => ?_⟩
  obtain ⟨hmap, hdig⟩ : (answerOrder (vbAnswer B hG hR hN z (productAffineCode B.code C) V t k
      r c)).map (Int.cast : ℤ → ℚ) = (blockMinValue (fun x => toLex (ν x)) (Q⁻¹).val r c).map
        (pack k (vbDen V n) (vbBeta B hG hR hN z V t k)) ∧
      ∀ γ : Lex (Fin k → ℚ), blockMinValue (fun x => toLex (ν x)) (Q⁻¹).val r c = ↑γ →
        IntDigits (vbDen V n) (vbR B hG hR hN z V t k) (ofLex γ) := h2 Q hQ r c
  change blockValue t k (vectorBlocksRaw B hG hR hN z (productAffineCode B.code C) V t k) r c = _
  rw [blockValue_vectorBlocksRaw]
  generalize blockMinValue (fun x => toLex (ν x)) (Q⁻¹).val r c = bv at hmap hdig ⊢
  unfold answerOrder at hmap
  unfold vbFinite
  split_ifs with hfl
  · simp only [hfl, ↓reduceIte, WithTop.map_coe] at hmap
    cases bv using WithTop.recTopCoe with
    | top =>
      rw [WithTop.map_top] at hmap
      exact absurd hmap WithTop.coe_ne_top
    | coe γ =>
      rw [WithTop.map_coe, WithTop.coe_eq_coe] at hmap
      have hT : (0 : ℤ) ≤ vbR B hG hR hN z V t k := by unfold vbR vbBound; positivity
      have hβk := vbBeta_pow_lt B hG hR hN z V t k
      have hden := fits_vbDen_outW B hG hR hN z V t k
      refine congrArg WithTop.some ((congrArg toLex (funext fun j => ?_)).trans (toLex_ofLex γ))
      obtain ⟨cj, hcj, hDj, hcT⟩ := digW_decode (D := vbDen V n) (W := Wo) hT rfl hβk
        (hdig γ rfl) hmap j
      have hfit : Fits Wo cj := by
        have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact j.elim0
        have h0 := one_le_vbRadix V n (vbDeg B hG hR hN z t)
        have hβle : vbBeta B hG hR hN z V t k ≤ vbBeta B hG hR hN z V t k ^ k :=
          le_self_pow₀ (by exact h0) (by omega)
        have hβR : vbBeta B hG hR hN z V t k = 2 * vbR B hG hR hN z V t k + 1 := rfl
        have hTβ : vbR B hG hR hN z V t k < vbBeta B hG hR hN z V t k := by omega
        exact lt_of_le_of_lt (hcT.trans hTβ.le) (hβle.trans_lt hβk)
      have he0 : vbEntry B hG hR hN z (productAffineCode B.code C) V t k r c 0 =
          vbDen V n := ite_eq_left_iff.2 fun h => absurd rfl h
      have hej : vbEntry B hG hR hN z (productAffineCode B.code C) V t k r c (j.val + 1) = cj := by
        rw [vbEntry, ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero _)),
          Nat.add_sub_cancel]
        exact hcj
      rw [he0, hej, wordInt_word hfit, wordInt_word hden]
      have hD0 : (vbDen V n : ℚ) ≠ 0 := by exact_mod_cast (vbDen_pos ν).ne'
      change (cj : ℚ) / vbDen V n = ofLex γ j
      rw [div_eq_iff hD0, mul_comm, hDj]
  · simp only [hfl, Bool.false_eq_true, ↓reduceIte, WithTop.map_top] at hmap
    cases bv using WithTop.recTopCoe with
    | top => rfl
    | coe γ =>
      rw [WithTop.map_coe] at hmap
      exact absurd hmap.symm WithTop.coe_ne_top

end

end Counting.VectorBlocks
