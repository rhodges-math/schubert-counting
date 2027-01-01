module

public import SchubertCounting.Paper.CountingVectorBlocksRun
public import SchubertCounting.Paper.CountingVectorBlocksAnswer

/-!
# Corollary 6.13

Let `h = h_0 = h_X h_Y` be the matrix size of Theorem 6.12, computed from `K, m_F, m_G, s`
alone (`vbH`). For a pencil `A` of size `t ≤ s`, `k` and the code of
`ν(q_1), …, ν(q_m) ∈ ℚ^k`, the procedure `vectorBlocksRaw` returns a first bit saying whether
`A(qZ)` is invertible and, if it is, for every pair of block indices `(r, c)` the minimum entry
valuation `min_{i,j} ν([A(qZ)⁻¹_{r,c}]_{ij})`, with `+∞` for a zero block.

As in the proof, the procedure applies Theorem 6.12 (`probePairBlocksRawS_correct`, on the
probe tuples of the tuples of Construction 7.36 for the inputs of (8.27)) with
`a_i = enc(ν(q_i))`; for a nonzero block the returned order is `enc(γ₁ - γ₂)` with
`d_ν (γ₁ - γ₂) ∈ [-R, R]^k` by (6.15) (`productBlocksRawS_order`), and its `k` base-`β`
digits after the shift `(β^k - 1)/2`, minus `R` and divided by `d_ν`, are the coordinates of
`γ₁ - γ₂` (`digW_decode`).

* `productBlocksRawS_order`: the answers of Theorem 6.12 are `enc` of the minimum valuations.
* `digW_decode`: decoding by base-`β` digits.
* `vectorBlocksRaw_correct`: **Corollary 6.13**.
-/

@[expose] public section

namespace Counting.VectorBlocks

open Complexity LinearProgramming AnchorBasis Finset VectorValuation ScalarBlocks FixedJoin
  CentralMultivar GaussSeries Matrix SkewFields OrderPrice

noncomputable section

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

/-- **The answers of Theorem 6.12 are packed valuations.** Under the hypotheses of
`productBlocksRawS_vector`, the first bit says whether `A(qZ)` is invertible and, if it is, the
order stored for the block `(i, j)` is `enc` of `min_{x,y} ν([A(qZ)⁻¹_{i,j}]_{xy})`, a vector
`γ` with `D γ ∈ [-2 s h² Rb, 2 s h² Rb]^L` when finite. -/
theorem productBlocksRawS_order (z : List Bool) (hv : B.Valid z) {s h : ℕ}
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
        (answerOrder (blockAnswer U s out i j)).map (Int.cast : ℤ → ℚ) =
            (blockMinValue V (Q⁻¹).val i j).map (pack L D β) ∧
          ∀ γ : Lex (Fin L → ℚ), blockMinValue V (Q⁻¹).val i j = ↑γ →
            IntDigits D (2 * (s * h * h : ℕ) * Rb) (ofLex γ) := by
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
  exact vectorBlock_order C hD hR0 hβ V hV a ha hU.unit hU.unit_spec Q hQ i j

/-- **Decoding by base-`β` digits.** Let `β = 2T + 1`, `β^k < 2^{W-1}`, and let `o = enc(γ)`
with `D γ ∈ [-T, T]^k`. Then the digit at place `k - 1 - j` of `o + (β^k - 1)/2`, read with
word division at width `W`, minus `T`, is the integer `D γ_j`. -/
theorem digW_decode {k : ℕ} {D β T o : ℤ} {W : ℕ} (hT : 0 ≤ T) (hβ : β = 2 * T + 1)
    (hfit : β ^ k < 2 ^ (W - 1)) {γ : Lex (Fin k → ℚ)} (hγ : IntDigits D T (ofLex γ))
    (ho : (o : ℚ) = pack k D β γ) (j : Fin k) :
    ∃ c : ℤ, VecVer.digW W β (o + vbShift β T k) (β ^ (k - 1 - j.val)) - T = c ∧
      (D : ℚ) * ofLex γ j = c ∧ |c| ≤ T := by
  choose c hc hcT using hγ
  have hβ0 : 0 < β := by omega
  have ho' : o = digitVal β (List.ofFn c) := by
    exact_mod_cast ho.trans (pack_eq_digitVal c hc)
  have hshift : vbShift β T k = digitVal β (List.ofFn fun _ : Fin k => T) := by
    rw [digitVal_ofFn, vbShift, ← Fin.sum_univ_eq_sum_range (fun j => T * β ^ (k - 1 - j)) k]
  let d : Fin k → ℤ := c + fun _ => T
  have hx : o + vbShift β T k = digitVal β (List.ofFn d) := by
    rw [ho', hshift, digitVal_ofFn_add]
  have hd : ∀ x ∈ List.ofFn d, 0 ≤ x ∧ x < β := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    have := abs_le.1 (hcT i)
    simp only [d, Pi.add_apply]
    omega
  obtain ⟨hx0, hx1⟩ := digitVal_bounds hβ0 (List.ofFn d) hd
  rw [List.length_ofFn] at hx1
  have hread := digitAt_digitVal hβ0 (List.ofFn d) hd j.val (by simp)
  simp only [List.length_ofFn, List.getElem_ofFn] at hread
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact j.elim0
  have hβk : β ≤ β ^ k := le_self_pow₀ (by omega) (by omega)
  have hP : β ^ (k - 1 - j.val) ≤ β ^ k := pow_le_pow_right₀ (by omega) (by omega)
  have hP0 : 0 < β ^ (k - 1 - j.val) := pow_pos hβ0 _
  have hfx : Fits W (o + vbShift β T k) := by
    unfold Fits
    rw [hx, abs_of_nonneg hx0]
    exact hx1.trans hfit
  have hfP : Fits W (β ^ (k - 1 - j.val)) := by
    unfold Fits
    rw [abs_of_pos hP0]
    exact hP.trans_lt hfit
  have hfβ : Fits W β := by
    unfold Fits
    rw [abs_of_pos hβ0]
    exact hβk.trans_lt hfit
  refine ⟨c j, ?_, hc j, hcT j⟩
  rw [VecVer.digW_eq hfx (hx ▸ hx0) hfP hP0 hfβ hβ0]
  change digitAt β (o + vbShift β T k) (k - 1 - j.val) - T = c j
  rw [hx, hread]
  simp [d]

/-! ### Bounds on the output width -/

variable (z V : List Bool) (t k : ℕ)

/-- `β^k < 2^{W-1}` for the output width `W`. -/
theorem vbBeta_pow_lt :
    vbBeta B hG hR hN z V t k ^ k < 2 ^ (vbOutW B hG hR hN z V t k - 1) := by
  have hβ := vbRadix_le V (vbCount (G := G) (R := R) z k) (vbDeg B hG hR hN z t)
  have h0 := one_le_vbRadix V (vbCount (G := G) (R := R) z k) (vbDeg B hG hR hN z t)
  have h1 : vbBeta B hG hR hN z V t k ^ k ≤ 2 ^ (k * (vbDigitW V (vbCount (G := G) (R := R) z k) +
      vbDeg B hG hR hN z t + 3)) := by
    rw [mul_comm k, pow_mul]
    exact pow_le_pow_left₀ (by omega) hβ k
  refine h1.trans_lt (pow_lt_pow_right₀ (by norm_num) ?_)
  unfold vbOutW vbW vbWidth
  omega

/-- `|d_ν| < 2^{W-1}` for the output width `W`. -/
theorem fits_vbDen_outW :
    Fits (vbOutW B hG hR hN z V t k) (vbDen V (vbCount (G := G) (R := R) z k)) := by
  refine (abs_vbDen_le V _).trans_lt (pow_lt_pow_right₀ (by norm_num) ?_)
  unfold vbOutW vbW vbWidth
  omega

end

end Counting.VectorBlocks
