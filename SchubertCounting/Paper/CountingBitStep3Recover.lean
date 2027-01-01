module

public import SchubertCounting.Paper.CountingBitStep3Probe
public import SchubertCounting.Paper.CountingBitStep2Orders
public import SchubertCounting.Paper.CountingBitStepTable

/-! # Lemma 8.16: recovering the products (8.11) from the probe tuple, and (8.17)

Let `S = probeTuple T e` (Construction 8.12) and let `A(T)` be invertible. For a row `η_r` and a
column `η_c` (the block `A(S)⁻¹_{r,c}` of (8.2) is the case `η_r = e_r^T`, `η_c = e_c`, by
`outMat_single_apply`), partition `f(S) = (Id ⊗ η_r) A(S)⁻¹ (Id ⊗ η_c)` into blocks of size `n`:

* every diagonal block is `f(T)` (`probe_output_diag`);
* **(8.17)** the first block row is
  `(f(T), -C A_1 R, …, -C A_{m_*} R, C A_0 R - E_{ee} f(T))` (`probe_output_letter`,
  `probe_output_last`), for `R = rowBlock A T η_c e`, `C = colBlock A T η_r e` of (8.11);
* `probeRead e F` reads the products `C A_i R` from the first block row of `F` (`probeRead_eq`),
  only by entry extraction, addition, negation and multiplication by `E_{ee}`; hence it is
  compatible with congruences modulo `π^k` (`probeRead_modPi`).

`probe_recovery` is Lemma 8.16; `probe_products_int` is its last assertion, from
Proposition 7.48 at `S` (`OutputPreservation`), which applies to `S` since invertibility of
pencils at `T` gives invertibility at `S` (`probe_preserves`).
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

noncomputable section

variable {D : Type} [DivisionRing D] {K : Type*} [Field K] [Algebra K D] {m a n : ℕ}

/-- Block `(j, k)` of an output `(Id ⊗ η_r) X (Id ⊗ η_c)` is the output of block `(j, k)` of
`Π^T X Π`. -/
theorem probeBlk_out
    (X : Matrix (Fin a × Fin ((m + 2) * n)) (Fin a × Fin ((m + 2) * n)) (Laur D))
    (ηr ηc : Fin a → Laur D) (j k : Fin (m + 2)) :
    probeBlk (repeatRow ηr * X * repeatCol ηc) j k =
      repeatRow ηr * pairBlock (X.submatrix (probeEquiv a m n) (probeEquiv a m n)) j k *
        repeatCol ηc := by
  refine Matrix.ext fun x y => ?_
  simp [probeBlk, pairBlock, probeEquiv, Matrix.mul_apply, repeatRow, repeatCol,
    Fintype.sum_prod_type, ite_mul, mul_ite]

variable {T : Fin m → Matrix (Fin n) (Fin n) K} {e : Fin n}
  {A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)}

private theorem probe_out_blocks (hT : IsUnit (tensMat A (optLetter T)))
    (ηr ηc : Fin a → Laur D) (j k : Fin (m + 2)) :
    probeBlk (tupOut A (probeTuple T e) ηr ηc) j k =
      repeatRow ηr * (if j = k then Ring.inverse (tensMat A (optLetter T)) else if j = 0 then
        -(Ring.inverse (tensMat A (optLetter T)) * probeRowBlock A T e k *
          Ring.inverse (tensMat A (optLetter T))) else 0) * repeatCol ηc := by
  rw [tupOut, outMat, probeBlk_out, probe_inverse A T e hT]
  rfl

/-- **Lemma 8.16**: every diagonal block of `f(S)` is `f(T)`. -/
theorem probe_output_diag (hT : IsUnit (tensMat A (optLetter T))) (ηr ηc : Fin a → Laur D)
    (j : Fin (m + 2)) :
    probeBlk (tupOut A (probeTuple T e) ηr ηc) j j = tupOut A T ηr ηc := by
  rw [probe_out_blocks hT, ite_eq_left rfl]
  rfl

/-- **(8.17)**, middle blocks: block `(0, i)` of `f(S)` is `-C A_i R`. -/
theorem probe_output_letter (hT : IsUnit (tensMat A (optLetter T))) (ηr ηc : Fin a → Laur D)
    (i : Fin m) :
    probeBlk (tupOut A (probeTuple T e) ηr ηc) 0 (probeCol i) =
      -(colBlock A T ηr e * A (some i) * rowBlock A T ηc e) := by
  rw [probe_out_blocks hT, ite_eq_right (zero_ne_probeCol i), ite_eq_left rfl, probeRowBlock,
    optBlock_probeCol]
  obtain ⟨u, hu⟩ := hT
  have h := individual_output (K := K) A u ηr ηc (some i) e
  rw [upperOutput_eq] at h
  rw [colBlock, rowBlock, ← hu, Ring.inverse_unit, Matrix.mul_neg, Matrix.neg_mul]
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

/-- **(8.17)**, last block: block `(0, m_* + 1)` of `f(S)` is `C A_0 R - E_{ee} f(T)`. -/
theorem probe_output_last (hT : IsUnit (tensMat A (optLetter T))) (ηr ηc : Fin a → Laur D) :
    probeBlk (tupOut A (probeTuple T e) ηr ηc) 0 (Fin.last (m + 1)) =
      colBlock A T ηr e * A none * rowBlock A T ηc e -
        Matrix.single e e 1 * tupOut A T ηr ηc := by
  rw [probe_out_blocks hT, ite_eq_right zero_ne_last', ite_eq_left rfl, probeRowBlock,
    optBlock_last]
  obtain ⟨u, hu⟩ := hT
  have h := simultaneous_output A T u hu ηr ηc e
  rw [upperOutput_eq] at h
  rw [colBlock, rowBlock, tupOut, outMat, ← hu, Ring.inverse_unit, Matrix.mul_neg,
    Matrix.neg_mul]
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

/-- The readback of the products (8.11) from the first block row of `F` (8.17): entry `none`
is block `(0, m_* + 1)` plus `E_{ee}` times block `(0, 0)`, entry `some i` is minus block
`(0, i)`. -/
def probeRead (e : Fin n) (F : Matrix (Fin ((m + 2) * n)) (Fin ((m + 2) * n)) (Laur D)) :
    Option (Fin m) → Matrix (Fin n) (Fin n) (Laur D) :=
  contractedCoeffs (probeBlk F 0 0) (fun i => probeBlk F 0 (probeCol i))
    (probeBlk F 0 (Fin.last (m + 1))) e

/-- **Lemma 8.16**: the first block row of `f(S)` gives every product `C A_i R`,
`0 ≤ i ≤ m_*`. -/
theorem probeRead_eq (hT : IsUnit (tensMat A (optLetter T))) (ηr ηc : Fin a → Laur D)
    (i : Option (Fin m)) :
    probeRead e (tupOut A (probeTuple T e) ηr ηc) i =
      colBlock A T ηr e * A i * rowBlock A T ηc e := by
  cases i with
  | none =>
    rw [probeRead, contractedCoeffs, probe_output_last hT, probe_output_diag hT, sub_add_cancel]
  | some i => rw [probeRead, contractedCoeffs, probe_output_letter hT, neg_neg]

/-- The readback is compatible with congruences modulo `π^k` of the first block row. -/
theorem probeRead_modPi {k : ℤ} {F F' : Matrix (Fin ((m + 2) * n)) (Fin ((m + 2) * n)) (Laur D)}
    (h : ∀ l, ModPi k (probeBlk F 0 l) (probeBlk F' 0 l)) (e : Fin n) (i : Option (Fin m)) :
    ModPi k (probeRead e F i) (probeRead e F' i) :=
  contractedCoeffs_modPi (h 0) (fun _ => h _) (h _) e i

/-- **Lemma 8.16.** Let `S` be the tuple of Construction 8.12. Then `A(S)` is invertible exactly
when `A(T)` is. If `A(T)` is invertible, then for every row `η_r` and column `η_c`, each diagonal
block of `f(S)` is `f(T)`, the first block row of `f(S)` is **(8.17)**
`(f(T), -C A_1 R, …, -C A_{m_*} R, C A_0 R - E_{ee} f(T))`, and it determines all the products
(8.11): `η_r R` and `C η_c` are row and column `e` of block `(0, 0)`, and `C A_i R` is
`probeRead e f(S) i`. -/
theorem probe_recovery (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D))
    (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n) :
    (IsUnit (tensMat A (optLetter (probeTuple T e))) ↔ IsUnit (tensMat A (optLetter T))) ∧
      (IsUnit (tensMat A (optLetter T)) → ∀ ηr ηc : Fin a → Laur D,
        (∀ j, probeBlk (tupOut A (probeTuple T e) ηr ηc) j j = tupOut A T ηr ηc) ∧
        (∀ i, probeBlk (tupOut A (probeTuple T e) ηr ηc) 0 (probeCol i) =
          -(colBlock A T ηr e * A (some i) * rowBlock A T ηc e)) ∧
        probeBlk (tupOut A (probeTuple T e) ηr ηc) 0 (Fin.last (m + 1)) =
          colBlock A T ηr e * A none * rowBlock A T ηc e -
            Matrix.single e e 1 * tupOut A T ηr ηc ∧
        (ηr ᵥ* rowBlock A T ηc e = fun j => probeBlk (tupOut A (probeTuple T e) ηr ηc) 0 0 e j) ∧
        (colBlock A T ηr e *ᵥ ηc = fun i => probeBlk (tupOut A (probeTuple T e) ηr ηc) 0 0 i e) ∧
        ∀ i, colBlock A T ηr e * A i * rowBlock A T ηc e =
          probeRead e (tupOut A (probeTuple T e) ηr ηc) i) := by
  refine ⟨probe_isUnit_iff A T e, fun hT ηr ηc => ⟨probe_output_diag hT ηr ηc,
    probe_output_letter hT ηr ηc, probe_output_last hT ηr ηc, ?_, ?_,
    fun i => (probeRead_eq hT ηr ηc i).symm⟩⟩
  · rw [probe_output_diag hT, vecMul_rowBlock]
    rfl
  · rw [probe_output_diag hT, colBlock_mulVec]
    rfl

/-- The probe tuple has positive size `(m_* + 2) n` when `n > 0`. -/
theorem probe_size_pos (hn : 0 < n) : 0 < (m + 2) * n :=
  Nat.mul_pos (Nat.succ_pos _) hn

/-- By Lemma 8.16, every affine linear pencil over `𝔅` invertible at `T` is invertible at the
probe tuple, so `S` satisfies the hypothesis of Proposition 7.48. -/
theorem probe_preserves (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n) (s : ℕ) :
    ∀ b, b ≤ s → ∀ C : Option (Fin m) → Matrix (Fin b) (Fin b) D,
      IsUnit (tensMat C (optLetter T)) → IsUnit (tensMat C (optLetter (probeTuple T e))) :=
  fun _ _ C h => (probe_isUnit_iff C T e).mpr h

variable {s H : ℕ}

/-- Proposition 7.48 at the probe tuple: for `A(𝖦)` invertible, `A(T)` and `A(S)` are
invertible and the outputs at `𝖦`, `T` and `S` have the same minimum entry order, with
invertible initial matrices when `f(𝖦) ≠ 0`. -/
theorem probe_orders (hP : OutputPreservation D T s H) (ha : 1 ≤ a) (has : a ≤ s)
    (hA : IsUnit (genEval A H)) :
    IsUnit (tensMat A (optLetter T)) ∧ IsUnit (tensMat A (optLetter (probeTuple T e))) ∧
      ∀ ηr ηc : Fin a → Laur D,
        minOrd (genOut A H ηr ηc) = minOrd (tupOut A T ηr ηc) ∧
        minOrd (genOut A H ηr ηc) = minOrd (tupOut A (probeTuple T e) ηr ηc) ∧
        (genOut A H ηr ηc ≠ 0 → IsUnit (initMat (genOut A H ηr ηc)) ∧
          IsUnit (initMat (tupOut A T ηr ηc)) ∧
          IsUnit (initMat (tupOut A (probeTuple T e) ηr ηc))) :=
  hP.2 (probe_size_pos hP.1) (probeTuple T e) (probe_preserves T e s) ha has A hA

/-- **Lemma 8.16**, last assertion: if `A(𝖦)` is invertible and `f(𝖦)` is integral, then
`f(S)` is integral by Proposition 7.48, and hence so are `η_r R`, `C η_c` and every `C A_i R`. -/
theorem probe_products_int (hP : OutputPreservation D T s H) (ha : 1 ≤ a) (has : a ≤ s)
    (hA : IsUnit (genEval A H)) {ηr ηc : Fin a → Laur D} (hf : IsIntMat (genOut A H ηr ηc)) :
    IsIntMat (tupOut A (probeTuple T e) ηr ηc) ∧
      (∀ j, IsIntL ((ηr ᵥ* rowBlock A T ηc e) j)) ∧
      (∀ i, IsIntL ((colBlock A T ηr e *ᵥ ηc) i)) ∧
      ∀ i, IsIntMat (colBlock A T ηr e * A i * rowBlock A T ηc e) := by
  obtain ⟨hT, -, hO⟩ := probe_orders (e := e) hP ha has hA
  have hS : IsIntMat (tupOut A (probeTuple T e) ηr ηc) := by
    rw [isIntMat_iff_minOrd, ← (hO ηr ηc).2.1]
    exact (isIntMat_iff_minOrd _).mp hf
  have hB : ∀ j k, IsIntMat (probeBlk (tupOut A (probeTuple T e) ηr ηc) j k) :=
    fun _ _ _ _ => hS _ _
  obtain ⟨-, -, -, hR, hC, hP'⟩ := (probe_recovery A T e).2 hT ηr ηc
  refine ⟨hS, fun j => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hR]
    exact hB 0 0 e j
  · rw [hC]
    exact hB 0 0 i e
  · rw [hP']
    exact contractedCoeffs_integral _ _ _ e (hB 0 0) (fun _ => hB _ _) (hB _ _) i

end

end Counting.BitStep
