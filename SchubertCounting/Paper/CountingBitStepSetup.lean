module

public import SchubertCounting.Paper.CountingPreserveSetup
public import SchubertCounting.Paper.CountingFixedJoinAssembly
public import SchubertCounting.Paper.CountingFixedJoinConstant
public import SchubertCounting.Paper.CountingRankOrdTrunc

/-! # The setting of §8.1: bits, congruences, the block row `R` and block column `C`

The objects of §8.1 in the setting of §7.3 (`Counting.Preserve`): a pencil
`A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)` over `𝔅(π) = D((π))`, a tuple `T` of
`n × n` matrices over `K`, evaluations `A(S) = tensMat A (optLetter S)` and outputs
`f(S) = outMat (A(S)) η_r η_c`.

* (8.2) `bitPencil ε A`: `A'_i = π^{ε_i} A_i`.
* `ModPi k X Y`: `X ≡ Y (mod π^k)`.
* (8.8) `rowBlock A T η_c e` and `colBlock A T η_r e`: the block row `R` and block column `C`
  at the copy index `e` (the basis column `e_1` of the text is a general basis column `e`).
* `coefficient_eq`: `(Id ⊗ C) A'(S) (Id ⊗ R) = ∑_i S_i ⊗ (C A'_i R)`.
* `TablePoint T e`: the tuples of the table `𝒯`, namely `T` and the joins with upper blocks
  `B_i = P` for one `i` or `B_i = T_i P` for all `i`, where `P = E_{ee}`.
* `OutputOrders T H a`: the conclusion of Proposition 7.48 for all pencils of size
  `a`; `BitBound m H a`: the conclusion of Lemma 8.3.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

noncomputable section

variable {D : Type} [DivisionRing D]

section Scale

variable {l m n : Type*}

/-- Scaling the left factor by `π^b` scales the product. -/
theorem piScale_mulL [Fintype m] (b : ℤ) (X : Matrix l m (Laur D)) (Y : Matrix m n (Laur D)) :
    piScale b X * Y = piScale b (X * Y) := by
  refine Matrix.ext fun i j => ?_
  simp only [piScale, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

/-- Scaling the right factor by `π^b` scales the product, since `π` is central. -/
theorem mul_piScaleR [Fintype m] (b : ℤ) (X : Matrix l m (Laur D)) (Y : Matrix m n (Laur D)) :
    X * piScale b Y = piScale b (X * Y) := by
  refine Matrix.ext fun i j => ?_
  simp only [piScale, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← piPow_comm b (X i k), mul_assoc]

/-- Successive scalings add their exponents. -/
theorem piScale_piScale_add (a b : ℤ) (X : Matrix m n (Laur D)) :
    piScale a (piScale b X) = piScale (a + b) X := by
  refine Matrix.ext fun i j => ?_
  simp only [piScale, Matrix.of_apply, ← mul_assoc, piPow_mul]

end Scale

section Congruence

variable {l m n : Type*}

/-- **Congruence modulo `π^k`**: `X - Y` is `π^k` times an integral matrix. For integral
matrices this says that the coefficients of `1, π, …, π^{k-1}` agree. -/
def ModPi (k : ℤ) (X Y : Matrix m n (Laur D)) : Prop :=
  IsIntMat (piScale (-k) (X - Y))

/-- Equal matrices are congruent. -/
theorem ModPi.of_eq {k : ℤ} {X Y : Matrix m n (Laur D)} (h : X = Y) : ModPi k X Y := by
  subst h
  intro i j t _
  simp only [sub_self, piScale, Matrix.of_apply, Matrix.zero_apply, mul_zero]
  rfl

private theorem mul_sub_swap {S : Type*} [Ring S] (c x y : S) : c * (y - x) = -(c * (x - y)) := by
  rw [← mul_neg, neg_sub]

/-- Multiplying on the left by an integral matrix preserves congruences. -/
theorem ModPi.mul_left [Fintype l] {k : ℤ} {Y : Matrix m l (Laur D)} (hY : IsIntMat Y)
    {X X' : Matrix l n (Laur D)} (h : ModPi k X X') : ModPi k (Y * X) (Y * X') := by
  unfold ModPi
  rw [← Matrix.mul_sub, ← mul_piScaleR]
  exact isIntMat_mul hY h

/-- Multiplying on the right by an integral matrix preserves congruences. -/
theorem ModPi.mul_right [Fintype l] {k : ℤ} {Y : Matrix l n (Laur D)} (hY : IsIntMat Y)
    {X X' : Matrix m l (Laur D)} (h : ModPi k X X') : ModPi k (X * Y) (X' * Y) := by
  unfold ModPi
  rw [← Matrix.sub_mul, ← piScale_mulL]
  exact isIntMat_mul h hY

end Congruence

variable {K : Type*} [Field K] [Algebra K D] {m a n p : ℕ}

/-- **(8.2)** Increasing the exponents by the bits `ε`: `A'_i = π^{ε_i} A_i` for
`0 ≤ i ≤ m` (`none` is the constant coefficient). -/
def bitPencil (ε : Option (Fin m) → Bool) (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) :
    Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D) :=
  fun i => piScale ((ε i).toNat : ℤ) (A i)

/-- **(8.8)** The block row `R = (e^T ⊗ Id_a) A(T)⁻¹ (Id ⊗ η_c)` of size `a × n`. -/
def rowBlock (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D))
    (T : Fin m → Matrix (Fin n) (Fin n) K) (ηc : Fin a → Laur D) (e : Fin n) :
    Matrix (Fin a) (Fin n) (Laur D) :=
  rightSlice e (Ring.inverse (tensMat A (optLetter T)) * repeatCol ηc)

/-- **(8.8)** The block column `C = (Id ⊗ η_r) A(T)⁻¹ (e ⊗ Id_a)` of size `n × a`. -/
def colBlock (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D))
    (T : Fin m → Matrix (Fin n) (Fin n) K) (ηr : Fin a → Laur D) (e : Fin n) :
    Matrix (Fin n) (Fin a) (Laur D) :=
  leftSlice e (repeatRow ηr * Ring.inverse (tensMat A (optLetter T)))

/-- Contracting the slice of `X (Id ⊗ η_c)` at `e` with a row `θ` gives row `e` of
`(Id ⊗ θ) X (Id ⊗ η_c)`. -/
theorem vecMul_rightSlice (X : Matrix (Fin a × Fin n) (Fin a × Fin n) (Laur D))
    (θ ηc : Fin a → Laur D) (e : Fin n) :
    θ ᵥ* rightSlice e (X * repeatCol ηc) =
      fun j => (repeatRow θ * X * repeatCol ηc : Matrix (Fin n) (Fin n) (Laur D)) e j := by
  funext j
  rw [Matrix.mul_assoc]
  simp [vecMul, dotProduct, rightSlice, repeatRow, Matrix.mul_apply, Fintype.sum_prod_type,
    ite_mul]

/-- Contracting the slice of `(Id ⊗ η_r) X` at `e` with a column `θ` gives column `e` of
`(Id ⊗ η_r) X (Id ⊗ θ)`. -/
theorem leftSlice_mulVec (X : Matrix (Fin a × Fin n) (Fin a × Fin n) (Laur D))
    (ηr θ : Fin a → Laur D) (e : Fin n) :
    leftSlice e (repeatRow ηr * X) *ᵥ θ =
      fun i => (repeatRow ηr * X * repeatCol θ : Matrix (Fin n) (Fin n) (Laur D)) i e := by
  funext i
  simp [mulVec, dotProduct, leftSlice, repeatCol, Matrix.mul_apply, Fintype.sum_prod_type,
    mul_ite]

/-- **(8.8)** `η_r R` is row `e` of `f(T)`. -/
theorem vecMul_rowBlock (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D))
    (T : Fin m → Matrix (Fin n) (Fin n) K) (ηr ηc : Fin a → Laur D) (e : Fin n) :
    ηr ᵥ* rowBlock A T ηc e = fun j => outMat (tensMat A (optLetter T)) ηr ηc e j :=
  vecMul_rightSlice _ ηr ηc e

/-- **(8.8)** `C η_c` is column `e` of `f(T)`. -/
theorem colBlock_mulVec (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D))
    (T : Fin m → Matrix (Fin n) (Fin n) K) (ηr ηc : Fin a → Laur D) (e : Fin n) :
    colBlock A T ηr e *ᵥ ηc = fun i => outMat (tensMat A (optLetter T)) ηr ηc i e :=
  leftSlice_mulVec _ ηr ηc e

/-- `(Id_p ⊗ C) A'(S) (Id_p ⊗ R) = ∑_i S_i ⊗ (C A'_i R)`, and `C A'_i R = π^{ε_i} C A_i R`. -/
theorem coefficient_eq (ε : Option (Fin m) → Bool)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (C : Matrix (Fin n) (Fin a) (Laur D))
    (R : Matrix (Fin a) (Fin n) (Laur D)) (S : Fin m → Matrix (Fin p) (Fin p) K) :
    copyDiag C * tensMat (bitPencil ε A) (optLetter S) * copyDiag R =
      rectTensor (fun i => piScale ((ε i).toNat : ℤ) (C * A i * R)) (optLetter S) :=
  copyDiag_bit_contract ε C A R (optLetter S)

/-- The upper blocks of the simultaneous join of the table: `B_i = T_i P` with `P = E_{ee}`. -/
def simUpper (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n) :
    Fin m → Matrix (Fin n) (Fin n) K :=
  fun i => T i * Matrix.single e e 1

/-- The tuples of the table `𝒯`: `T`, the joins with `B_i = P` and `B_j = 0` for `j ≠ i`
(`FixedJoin.individual i e`), and the join with `B_i = T_i P` for all `i`. -/
inductive TablePoint (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n) :
    {p : ℕ} → (Fin m → Matrix (Fin p) (Fin p) K) → Prop
  | base : TablePoint T e T
  | indiv (i : Fin m) : TablePoint T e (constJoin T (individual i e))
  | simul : TablePoint T e (constJoin T (simUpper T e))

/-- The generic output `f(𝖦)` at size `H`. -/
def genOut (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (H : ℕ)
    (ηr ηc : Fin a → Laur D) : Matrix (Fin H) (Fin H) (Laur (Frac D (FoldedPassiveVar m H))) :=
  outMat (genEval A H) (fun i => mapL foldedFractionConst (ηr i))
    (fun i => mapL foldedFractionConst (ηc i))

/-- The output `f(S)` at a tuple `S` over `K`. -/
def tupOut (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D))
    (S : Fin m → Matrix (Fin p) (Fin p) K) (ηr ηc : Fin a → Laur D) :
    Matrix (Fin p) (Fin p) (Laur D) :=
  outMat (tensMat A (optLetter S)) ηr ηc

variable (D) in
/-- **The conclusion of Proposition 7.48** for every pencil of size `a` at `T`: if
`A(𝖦)` is invertible at size `H`, then `A(T)` is invertible, and for every row `η_r`, column
`η_c` and constant join `T(B)`, the outputs at `𝖦`, `T` and `T(B)` have the same minimum entry
order, with invertible initial matrices when `f(𝖦) ≠ 0`. -/
def OutputOrders (T : Fin m → Matrix (Fin n) (Fin n) K) (H a : ℕ) : Prop :=
  ∀ A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D), IsUnit (genEval A H) →
    IsUnit (tensMat A (optLetter T)) ∧
      ∀ (ηr ηc : Fin a → Laur D) (B : Fin m → Matrix (Fin n) (Fin n) K),
        minOrd (genOut A H ηr ηc) = minOrd (tupOut A T ηr ηc) ∧
          minOrd (genOut A H ηr ηc) = minOrd (tupOut A (constJoin T B) ηr ηc) ∧
          (genOut A H ηr ηc ≠ 0 → IsUnit (initMat (genOut A H ηr ηc)) ∧
            IsUnit (initMat (tupOut A T ηr ηc)) ∧
            IsUnit (initMat (tupOut A (constJoin T B) ηr ηc)))

variable (D m) in
/-- **The conclusion of Lemma 8.3** for pencils of size `a` at the generic size `H`: the bit
change keeps `A(𝖦)` invertible, and `f(𝖦)`, `f'(𝖦)` are both zero or have minimum entry orders
differing by at most `a`. -/
def BitBound (H a : ℕ) : Prop :=
  ∀ (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (ε : Option (Fin m) → Bool),
    IsUnit (genEval A H) → IsUnit (genEval (bitPencil ε A) H) ∧
      ∀ ηr ηc : Fin a → Laur D,
        (genOut (bitPencil ε A) H ηr ηc = 0 ↔ genOut A H ηr ηc = 0) ∧
        (genOut A H ηr ηc ≠ 0 → ∃ d d' : ℤ, minOrd (genOut A H ηr ηc) = d ∧
          minOrd (genOut (bitPencil ε A) H ηr ηc) = d' ∧ |d' - d| ≤ a)

end

end Counting.BitStep
