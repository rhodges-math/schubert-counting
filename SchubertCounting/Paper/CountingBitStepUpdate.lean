module

public import SchubertCounting.Paper.CountingBitStepFactors

/-! # Proposition 8.23: one bit update from the table

For `S ∈ 𝒯` of size `p`, the congruence (8.24)
`(∑_i S_i ⊗ C A'_i R) x̃ ≡ π^b (Id_p ⊗ C η_c) (mod π^k)` has an integral solution, and every
integral solution gives (8.25) `π^b (Id_p ⊗ η_r R) x̃ ≡ π^{2b} f'(S) (mod π^k)`. The coefficient
matrix is formed from the table by the product readback (`bit_products`) and the identity
`(Id ⊗ C) A'(S) (Id ⊗ R) = ∑_i S_i ⊗ (C A'_i R)`; the proof uses the witnesses of Lemma 8.21.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

noncomputable section

variable {D : Type} [DivisionRing D] {K : Type*} [Field K] [Algebra K D] {m a n H p : ℕ}
  {T : Fin m → Matrix (Fin n) (Fin n) K} {e : Fin n}
  {A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)} {S : Fin m → Matrix (Fin p) (Fin p) K}

/-- The coefficient matrix of (8.24): `(Id_p ⊗ C) A'(S) (Id_p ⊗ R)`. -/
def bitSystem (ε : Option (Fin m) → Bool) (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D))
    (T : Fin m → Matrix (Fin n) (Fin n) K) (S : Fin m → Matrix (Fin p) (Fin p) K)
    (ηr ηc : Fin a → Laur D) (e : Fin n) : Matrix (Fin n × Fin p) (Fin n × Fin p) (Laur D) :=
  copyDiag (colBlock A T ηr e) * tensMat (bitPencil ε A) (optLetter S) *
    copyDiag (rowBlock A T ηc e)

/-- The right-hand side of (8.24): `π^b (Id_p ⊗ C η_c)`. -/
def bitRhs (b : ℕ) (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D))
    (T : Fin m → Matrix (Fin n) (Fin n) K) (ηr ηc : Fin a → Laur D) (e : Fin n) :
    Matrix (Fin n × Fin p) (Fin p) (Laur D) :=
  piScale (b : ℤ) (copyDiag (colBlock A T ηr e) * repeatCol ηc)

/-- The multiplier of (8.25): `π^b (Id_p ⊗ η_r R)`. -/
def bitReadout (b : ℕ) (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D))
    (T : Fin m → Matrix (Fin n) (Fin n) K) (ηr ηc : Fin a → Laur D) (e : Fin n) :
    Matrix (Fin p) (Fin n × Fin p) (Laur D) :=
  piScale (b : ℤ) (repeatRow ηr * copyDiag (rowBlock A T ηc e))

/-- The coefficient matrix of (8.24) is `∑_i S_i ⊗ π^{ε_i} C A_i R`; it is integral and formed from
the table by the product readback. -/
theorem bitSystem_spec (hO : OutputOrders D T H a) (hA : IsUnit (genEval A H))
    (ε : Option (Fin m) → Bool) {ηr ηc : Fin a → Laur D} (hf : IsIntMat (genOut A H ηr ηc)) :
    bitSystem ε A T S ηr ηc e = rectTensor (fun i => piScale ((ε i).toNat : ℤ)
        (tableRead T e A ηr ηc i)) (optLetter S) ∧ IsIntMat (bitSystem ε A T S ηr ηc e) := by
  obtain ⟨-, -, hint, -, -, hread⟩ := bit_products hO hA hf e
  have h : bitSystem ε A T S ηr ηc e = rectTensor (fun i => piScale ((ε i).toNat : ℤ)
      (tableRead T e A ηr ηc i)) (optLetter S) := by
    rw [bitSystem, coefficient_eq]
    simp only [hread]
  refine ⟨h, ?_⟩
  rw [h]
  refine rectTensor_bit_integral ε _ (optLetter S) (fun i => ?_) fun _ _ _ => isIntL_C _
  rw [← hread]
  exact hint i

/-- **(8.24)** The congruence has an integral solution: `x` of Lemma 8.21 solves it exactly. -/
theorem bit_congruence (hO : OutputOrders D T H a) (hBit : BitBound D m H a)
    (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool) (ηr ηc : Fin a → Laur D)
    (hS : TablePoint T e S) (b : ℕ) (hb : a ≤ b) (k : ℤ) :
    ∃ x : Matrix (Fin n × Fin p) (Fin p) (Laur D), IsIntMat x ∧
      ModPi k (bitSystem ε A T S ηr ηc e * x) (bitRhs b A T ηr ηc e) := by
  obtain ⟨⟨x, hx, hX⟩, -⟩ := bit_factors hO hBit hA ε ηr ηc hS b hb
  have hU := (tablePoint_orders hO (hBit A ε hA).1 hS ηr ηc).1
  refine ⟨x, hx, ModPi.of_eq ?_⟩
  rw [bitSystem, Matrix.mul_assoc, ← hX, mul_piScaleR, bitRhs, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ (Ring.inverse _), Ring.mul_inverse_cancel _ hU, Matrix.mul_one]

/-- **(8.25)** Every integral solution of the congruence (8.24) gives
`π^b (Id_p ⊗ η_r R) x̃ ≡ π^{2b} f'(S) (mod π^k)`. -/
theorem bit_answer (hO : OutputOrders D T H a) (hBit : BitBound D m H a)
    (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool) (ηr ηc : Fin a → Laur D)
    (hS : TablePoint T e S) (b : ℕ) (hb : a ≤ b) (k : ℤ)
    (x : Matrix (Fin n × Fin p) (Fin p) (Laur D))
    (hcong : ModPi k (bitSystem ε A T S ηr ηc e * x) (bitRhs b A T ηr ηc e)) :
    ModPi k (bitReadout b A T ηr ηc e * x)
      (piScale (2 * (b : ℤ)) (tupOut (bitPencil ε A) S ηr ηc)) := by
  obtain ⟨-, ⟨y, hy, hY⟩⟩ := bit_factors hO hBit hA ε ηr ηc hS b hb
  have hU := (tablePoint_orders hO (hBit A ε hA).1 hS ηr ηc).1
  have hyM : y * bitSystem ε A T S ηr ηc e = bitReadout b A T ηr ηc e := by
    rw [bitSystem, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hY, piScale_mulL, piScale_mulL,
      bitReadout, Matrix.mul_assoc (repeatRow ηr), Ring.inverse_mul_cancel _ hU, Matrix.mul_one]
  have hyR : y * bitRhs b A T ηr ηc e =
      piScale (2 * (b : ℤ)) (tupOut (bitPencil ε A) S ηr ηc) := by
    rw [bitRhs, mul_piScaleR, ← Matrix.mul_assoc, ← hY, piScale_mulL, piScale_piScale_add,
      two_mul, tupOut, outMat]
  rw [← hyM, Matrix.mul_assoc, ← hyR]
  exact ModPi.mul_left hy hcong

/-- **Proposition 8.23.** Let `A(𝖦)` be invertible, `f(𝖦)` integral, `k` an integer and `b ≥ a`.
For each `S ∈ 𝒯` of size `p`, the coefficient matrix of (8.24) is formed from the table and is
integral; the congruence (8.24) has an integral solution `x̃`; and every integral solution
satisfies (8.25) `π^b (Id_p ⊗ η_r R) x̃ ≡ π^{2b} f'(S) (mod π^k)`. -/
theorem bit_update (hO : OutputOrders D T H a) (hBit : BitBound D m H a)
    (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool) (ηr ηc : Fin a → Laur D)
    (hf : IsIntMat (genOut A H ηr ηc)) (hS : TablePoint T e S) (b : ℕ) (hb : a ≤ b) (k : ℤ) :
    (bitSystem ε A T S ηr ηc e = rectTensor (fun i => piScale ((ε i).toNat : ℤ)
        (tableRead T e A ηr ηc i)) (optLetter S) ∧ IsIntMat (bitSystem ε A T S ηr ηc e)) ∧
      (∃ x : Matrix (Fin n × Fin p) (Fin p) (Laur D), IsIntMat x ∧
        ModPi k (bitSystem ε A T S ηr ηc e * x) (bitRhs b A T ηr ηc e)) ∧
      ∀ x : Matrix (Fin n × Fin p) (Fin p) (Laur D), IsIntMat x →
        ModPi k (bitSystem ε A T S ηr ηc e * x) (bitRhs b A T ηr ηc e) →
        ModPi k (bitReadout b A T ηr ηc e * x)
          (piScale (2 * (b : ℤ)) (tupOut (bitPencil ε A) S ηr ηc)) :=
  ⟨bitSystem_spec hO hA ε hf, bit_congruence hO hBit hA ε ηr ηc hS b hb k,
    fun x _ hx => bit_answer hO hBit hA ε ηr ηc hS b hb k x hx⟩

end

end Counting.BitStep
