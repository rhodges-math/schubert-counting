module

public import SchubertCounting.Paper.CountingBitStep3Factors
public import SchubertCounting.Paper.CountingBitStepExample

/-! # Proposition 8.23, (8.24) and (8.25): one bit update at the probe tuple

Let `S = probeTuple T e` (Construction 8.12), `A` a pencil of size `1 ≤ a ≤ s` with `A(𝖦)`
invertible and `f(𝖦) = (Id ⊗ η_r) A(𝖦)⁻¹ (Id ⊗ η_c)` integral (the block `A(𝖦)⁻¹_{r,c}` for
`η_r = e_r^T`, `η_c = e_c`), `b ≥ a`, `k` an integer and `ε` a bit vector.

* The coefficient matrix `bitSystem ε A T S η_r η_c e = (C ⊗ Id_p) A_ε(S) (R ⊗ Id_p)` of (8.24)
  is `∑_i π^{ε_i} C A_i R ⊗ S_i`, formed from the first block row of `f(S)` by `probeRead`;
  it is integral. The right-hand side `π^b (C η_c ⊗ Id_p)` and the multiplier
  `π^b (η_r R ⊗ Id_p)` of (8.25) are formed from block `(0, 0)` of `f(S)`. Congruent first block
  rows modulo `π^k` give congruent products (`probeRead_modPi`).
* **(8.24)** `probe_congruence`: the congruence has an integral solution (`x_0` of Lemma 8.21).
* **(8.25)** `probe_answer`: every integral solution `x` gives
  `π^b (η_r R ⊗ Id_p) x ≡ π^{2b} f_ε(S) (mod π^k)` (multiplication by `y` of Lemma 8.21).
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

noncomputable section

variable {D : Type} [DivisionRing D] {K : Type*} [Field K] [Algebra K D] {m a n s H : ℕ}
  {T : Fin m → Matrix (Fin n) (Fin n) K} {e : Fin n}
  {A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)}

/-- The coefficient matrix of (8.24) at the probe tuple is `∑_i π^{ε_i} C A_i R ⊗ S_i` with the
products read from the first block row of `f(S)`, and it is integral when `f(𝖦)` is
(Lemma 8.16). The right-hand side and the multiplier of (8.25) are formed from block `(0, 0)`
of `f(S)`. -/
theorem probe_system_spec (hP : OutputPreservation D T s H) (ha : 1 ≤ a) (has : a ≤ s)
    (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool) {ηr ηc : Fin a → Laur D}
    (hf : IsIntMat (genOut A H ηr ηc)) (b : ℕ) :
    bitSystem ε A T (probeTuple T e) ηr ηc e = rectTensor (fun i => piScale ((ε i).toNat : ℤ)
        (probeRead e (tupOut A (probeTuple T e) ηr ηc) i)) (optLetter (probeTuple T e)) ∧
      IsIntMat (bitSystem ε A T (probeTuple T e) ηr ηc e) ∧
      (bitRhs b A T ηr ηc e : Matrix (Fin n × Fin ((m + 2) * n)) _ _) = piScale (b : ℤ)
        (Matrix.of fun q d => if q.2 = d then
          probeBlk (tupOut A (probeTuple T e) ηr ηc) 0 0 q.1 e else 0) ∧
      (bitReadout b A T ηr ηc e : Matrix (Fin ((m + 2) * n)) _ _) = piScale (b : ℤ)
        (Matrix.of fun c q => if c = q.2 then
          probeBlk (tupOut A (probeTuple T e) ηr ηc) 0 0 e q.1 else 0) := by
  obtain ⟨hT, -, -⟩ := probe_orders (e := e) hP ha has hA
  obtain ⟨-, -, -, hR, hC, hread⟩ := (probe_recovery A T e).2 hT ηr ηc
  obtain ⟨-, -, -, hint⟩ := probe_products_int (e := e) hP ha has hA hf
  have h : bitSystem ε A T (probeTuple T e) ηr ηc e = rectTensor (fun i => piScale
      ((ε i).toNat : ℤ) (probeRead e (tupOut A (probeTuple T e) ηr ηc) i))
      (optLetter (probeTuple T e)) := by
    rw [bitSystem, coefficient_eq]
    simp only [hread]
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [h]
    refine rectTensor_bit_integral ε _ _ (fun i => ?_) fun _ _ _ => isIntL_C _
    rw [← hread]
    exact hint i
  · rw [bitRhs, copyDiag_mul_repeatCol, hC]
  · rw [bitReadout, repeatRow_mul_copyDiag, hR]

/-- **(8.24)** The congruence `(∑_i π^{ε_i} C A_i R ⊗ S_i) x ≡ π^b (C η_c ⊗ Id_p) (mod π^k)` at
the probe tuple has an integral solution: `x_0` of Lemma 8.21 solves it exactly. -/
theorem probe_congruence (hP : OutputPreservation D T s H) (hBit : BitBound D m H a)
    (ha : 1 ≤ a) (has : a ≤ s) (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool)
    (ηr ηc : Fin a → Laur D) (b : ℕ) (hb : a ≤ b) (k : ℤ) :
    ∃ x : Matrix (Fin n × Fin ((m + 2) * n)) (Fin ((m + 2) * n)) (Laur D), IsIntMat x ∧
      ModPi k (bitSystem ε A T (probeTuple T e) ηr ηc e * x) (bitRhs b A T ηr ηc e) := by
  obtain ⟨hU, ⟨x, hx, hX⟩, -⟩ := probe_factors (e := e) hP hBit ha has hA ε ηr ηc b hb
  refine ⟨x, hx, ModPi.of_eq ?_⟩
  rw [bitSystem, Matrix.mul_assoc, hX, mul_piScaleR, bitRhs, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ (Ring.inverse _), Ring.mul_inverse_cancel _ hU, Matrix.mul_one]

/-- **(8.25)** Every integral solution `x` of the congruence (8.24) at the probe tuple satisfies
`π^b (η_r R ⊗ Id_p) x ≡ π^{2b} f_ε(S) (mod π^k)`, where `f_ε(S)` is the output of `A_ε` at `S`. -/
theorem probe_answer (hP : OutputPreservation D T s H) (hBit : BitBound D m H a)
    (ha : 1 ≤ a) (has : a ≤ s) (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool)
    (ηr ηc : Fin a → Laur D) (b : ℕ) (hb : a ≤ b) (k : ℤ)
    (x : Matrix (Fin n × Fin ((m + 2) * n)) (Fin ((m + 2) * n)) (Laur D))
    (hcong : ModPi k (bitSystem ε A T (probeTuple T e) ηr ηc e * x) (bitRhs b A T ηr ηc e)) :
    ModPi k (bitReadout b A T ηr ηc e * x)
      (piScale (2 * (b : ℤ)) (tupOut (bitPencil ε A) (probeTuple T e) ηr ηc)) := by
  obtain ⟨hU, -, ⟨y, hy, hY⟩⟩ := probe_factors (e := e) hP hBit ha has hA ε ηr ηc b hb
  have hyM : y * bitSystem ε A T (probeTuple T e) ηr ηc e = bitReadout b A T ηr ηc e := by
    rw [bitSystem, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hY, piScale_mulL, piScale_mulL,
      bitReadout, Matrix.mul_assoc (repeatRow ηr), Ring.inverse_mul_cancel _ hU, Matrix.mul_one]
  have hyR : y * bitRhs b A T ηr ηc e =
      piScale (2 * (b : ℤ)) (tupOut (bitPencil ε A) (probeTuple T e) ηr ηc) := by
    rw [bitRhs, mul_piScaleR, ← Matrix.mul_assoc, hY, piScale_mulL, piScale_piScale_add,
      two_mul, tupOut, outMat]
  rw [← hyM, Matrix.mul_assoc, ← hyR]
  exact ModPi.mul_left hy hcong

/-- **Proposition 8.23.** Let `T` satisfy the conclusion of Proposition 7.48 for the size bound
`s` and Lemma 8.3 hold for pencils of size `a`. Let `A` be an affine linear pencil of size
`1 ≤ a ≤ s` over `𝔅(π)` with `A(𝖦)` invertible and `f(𝖦)` integral, `S` the tuple of
Construction 8.12, `k` an integer and `b ≥ a`. Given `ε` and the first block row of `f(S)`
modulo `π^k`, the data of the congruence (8.24) are determined modulo `π^k`: the coefficient
matrix `∑_i π^{ε_i} C A_i R ⊗ S_i` is integral and formed from the first block row of `f(S)`,
and replacing that block row by a congruent one modulo `π^k` changes each `C A_i R` only modulo
`π^k`. The congruence (8.24) has an integral solution, and every integral solution `x`
satisfies (8.25) `π^b (η_r R ⊗ Id_p) x ≡ π^{2b} f_ε(S) (mod π^k)`. -/
theorem probe_update (hP : OutputPreservation D T s H) (hBit : BitBound D m H a)
    (ha : 1 ≤ a) (has : a ≤ s) (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool)
    {ηr ηc : Fin a → Laur D} (hf : IsIntMat (genOut A H ηr ηc)) (b : ℕ) (hb : a ≤ b) (k : ℤ) :
    (bitSystem ε A T (probeTuple T e) ηr ηc e = rectTensor (fun i => piScale ((ε i).toNat : ℤ)
        (probeRead e (tupOut A (probeTuple T e) ηr ηc) i)) (optLetter (probeTuple T e)) ∧
      IsIntMat (bitSystem ε A T (probeTuple T e) ηr ηc e)) ∧
    (∀ F : Matrix (Fin ((m + 2) * n)) (Fin ((m + 2) * n)) (Laur D),
      (∀ l, ModPi k (probeBlk (tupOut A (probeTuple T e) ηr ηc) 0 l) (probeBlk F 0 l)) →
        ∀ i, ModPi k (colBlock A T ηr e * A i * rowBlock A T ηc e) (probeRead e F i)) ∧
    (∃ x : Matrix (Fin n × Fin ((m + 2) * n)) (Fin ((m + 2) * n)) (Laur D), IsIntMat x ∧
      ModPi k (bitSystem ε A T (probeTuple T e) ηr ηc e * x) (bitRhs b A T ηr ηc e)) ∧
    ∀ x : Matrix (Fin n × Fin ((m + 2) * n)) (Fin ((m + 2) * n)) (Laur D), IsIntMat x →
      ModPi k (bitSystem ε A T (probeTuple T e) ηr ηc e * x) (bitRhs b A T ηr ηc e) →
      ModPi k (bitReadout b A T ηr ηc e * x)
        (piScale (2 * (b : ℤ)) (tupOut (bitPencil ε A) (probeTuple T e) ηr ηc)) := by
  obtain ⟨h1, h2, -, -⟩ := probe_system_spec (e := e) hP ha has hA ε hf b
  refine ⟨⟨h1, h2⟩, fun F hF i => ?_, probe_congruence hP hBit ha has hA ε ηr ηc b hb k,
    fun x _ hx => probe_answer hP hBit ha has hA ε ηr ηc b hb k x hx⟩
  obtain ⟨hT, -, -⟩ := probe_orders (e := e) hP ha has hA
  rw [← probeRead_eq hT ηr ηc i]
  exact probeRead_modPi hF e i

end

end Counting.BitStep
