module

public import SchubertCounting.Paper.CountingProbePairCodeStep
public import SchubertCounting.Paper.CountingProbePairCodeSolveEnc

/-!
# One iteration on codes computes the iteration on windows

A state `(d, W)` of the iteration is coded as `word U d ++ coeffWindowCode W`
(`tblStateCode`).

* `tblSubS_enc`, `tblStepYS_enc`, `tblStepXS_enc`: the blocks and the two list updates.
* `coeffWindowLeadS_eq`: the coded scan returns `tblLead`.
* `tblNormS_enc`: the normalization.
* `tblIterS_enc`: **the coded iteration is the code of `tblIter`.**
-/

@[expose] public section

namespace Counting.ProbePair

open Complexity FPLinearAlgebra LinearProgramming Matrix FixedJoin

variable {F : FieldCode} {z : List Bool}

/-- **The code of a state** `(d, W)` of the iteration: `word U d ++ window`. -/
def tblStateCode (F : FieldCode) (z : List Bool) (U : ℕ) {n M : ℕ}
    (st : ℤ × Matrix (Fin n × Fin M) (Fin n) (F.K z)) : List Bool :=
  word U st.1 ++ coeffWindowCode F st.2

/-- The order word of a coded state. -/
theorem tblStateCode_order (U : ℕ) {n M : ℕ} (st : ℤ × Matrix (Fin n × Fin M) (Fin n) (F.K z)) :
    (tblStateCode F z U st).take U = word U st.1 := by
  simp [tblStateCode]

/-- The window of a coded state. -/
theorem tblStateCode_window (U : ℕ) {n M : ℕ}
    (st : ℤ × Matrix (Fin n × Fin M) (Fin n) (F.K z)) :
    (tblStateCode F z U st).drop U = coeffWindowCode F st.2 := by
  simp [tblStateCode]

/-- The block `(i, j)` of a coded window is the code of `tblSub`. -/
theorem tblSubS_enc {n k : ℕ} (q : ℕ) (W : Matrix (Fin n × Fin k) (Fin n) (F.K z)) (i j : ℕ) :
    tblSubS F z (coeffWindowCode F W) q n k i j = coeffWindowCode F (tblSub q W i j) := by
  unfold tblSubS
  refine tblEntriesS_eq finProdFinEquiv.symm (Equiv.refl _) _ _ fun u c => ?_
  rw [tblAtS_enc]
  simp [tblSub, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]

/-- **The coded second-list update is the code of `tblStepY`.** -/
theorem tblStepYS_enc {m k : ℕ} (hY b p q : ℕ) (SY : Fin m → Matrix (Fin q) (Fin q) (F.K z))
    (bits : List Bool) (W : Matrix (Fin (p * q) × Fin k) (Fin (p * q)) (F.K z)) :
    tblStepYS F z (coeffWindowCode F W) (FPNormRank.subCode F z m q SY) bits m hY b p q k =
      coeffWindowCode F (tblStepY hY b p q SY (bitAt bits) W) := by
  unfold tblStepYS
  simp only [tblSubS_enc, tblUpdateS_enc]
  have hg : ∀ ij, (coeffWindowCode F (tblUpdate hY 1 b SY (bitAt bits)
      (tblSub q W (ij / p) (ij % p)))).length = q * (2 * k) * q * F.w z := fun ij => by
    rw [coeffWindowCode_length, coeffTableWidth]
  refine tblEntriesS_eq finProdFinEquiv.symm (Equiv.refl _) _ _ fun u c => ?_
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by
    have := c.isLt; simp [h] at this
  have hp : 0 < p := Nat.pos_of_ne_zero fun h => by
    have := c.isLt; simp [h] at this
  have hu : u.val / (2 * k) < p * q :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt (Nat.mul_comm _ _))
  have hi : u.val / (2 * k) / q < p := (Nat.div_lt_iff_lt_mul hq).mpr hu
  have hj : c.val / q < p := (Nat.div_lt_iff_lt_mul hq).mpr c.isLt
  have hij : u.val / (2 * k) / q * p + c.val / q < p * p := by
    calc u.val / (2 * k) / q * p + c.val / q < u.val / (2 * k) / q * p + p := by omega
      _ = (u.val / (2 * k) / q + 1) * p := by ring
      _ ≤ p * p := Nat.mul_le_mul_right _ hi
  rw [blockOf_flatMap hg _ _ hij, tblAtS_enc]
  have h1 : (u.val / (2 * k) / q * p + c.val / q) / p = u.val / (2 * k) / q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hj, Nat.zero_add]
  have h2 : (u.val / (2 * k) / q * p + c.val / q) % p = c.val / q := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  rw [h1, h2]
  simp [tblStepY, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]

/-- **The coded first-list update is the code of `tblStepX`.** -/
theorem tblStepXS_enc {m p k : ℕ} (hX b q : ℕ) (SX : Fin m → Matrix (Fin p) (Fin p) (F.K z))
    (bits : List Bool) (W : Matrix (Fin (p * q) × Fin k) (Fin (p * q)) (F.K z)) :
    tblStepXS F z (coeffWindowCode F W) (FPNormRank.subCode F z m p SX) bits m hX b p q k =
      coeffWindowCode F (tblStepX hX b q SX (bitAt bits) W) :=
  tblUpdateS_enc hX q b SX bits W

/-- The coded scan for the first nonzero coefficient returns `tblLead`. -/
theorem coeffWindowLeadS_eq {n k : ℕ} (W : Matrix (Fin n × Fin k) (Fin n) (F.K z)) :
    coeffWindowLeadS F z (coeffWindowCode F W) n n k = tblLead W := by
  unfold coeffWindowLeadS tblLead
  refine firstIdx_congr fun t ht => ?_
  rw [Bool.eq_false_iff, ne_eq, coeffSliceZeroS_enc F W ⟨t, ht⟩]
  refine not_congr ⟨fun h a ha c hc => ?_, fun h i j => ?_⟩
  · simp only [tblAt, ha, ht, hc, and_self, dite_true]
    exact h ⟨a, ha⟩ ⟨c, hc⟩
  · have := h i.val i.isLt j.val j.isLt
    simp only [tblAt, i.isLt, ht, j.isLt, and_self, dite_true] at this
    exact this

/-- **The coded normalization is the code of `tblNorm`.** -/
theorem tblNormS_enc {n k : ℕ} (U k₀ M b : ℕ) (c : Bool) (d : ℤ)
    (W : Matrix (Fin n × Fin k) (Fin n) (F.K z)) :
    tblNormS F z (coeffWindowCode F W) (word U d) n k k₀ M b c =
      tblStateCode F z U (tblNorm b c M k₀ d W) := by
  simp only [tblNormS, tblNorm, tblHead, dropCoeffWindowS_enc, coeffWindowLeadS_eq,
    tblStateCode, length_word, wadd_word, wsub_word]

/-- **The coded iteration is the code of `tblIter`**, with the two list updates `tblStepY` and
`tblStepX` and the bits `bitAt bitsY`, `bitAt bitsX`. -/
theorem tblIterS_enc {mX mY : ℕ} (hX hY b p q U : ℕ) (c : Bool)
    (SX : Fin mX → Matrix (Fin p) (Fin p) (F.K z)) (SY : Fin mY → Matrix (Fin q) (Fin q) (F.K z))
    (bitsX bitsY : List Bool) (st : ℤ × Matrix (Fin (p * q) × Fin (6 * b)) (Fin (p * q)) (F.K z)) :
    tblIterS F z (FPNormRank.subCode F z mX p SX) (FPNormRank.subCode F z mY q SY) bitsX bitsY
        (tblStateCode F z U st) mX mY hX hY b p q U c =
      tblStateCode F z U (tblIter b c (tblStepY hY b p q SY (bitAt bitsY))
        (tblStepX hX b q SX (bitAt bitsX)) st) := by
  unfold tblIterS tblIter
  simp only [tblStateCode_order, tblStateCode_window, doubleCoeffWindowS_enc, tblStepYS_enc,
    wadd_word]
  rw [show st.1 + st.1 = 2 * st.1 by ring, tblNormS_enc]
  simp only [tblStateCode_order, tblStateCode_window, tblStepXS_enc, tblNormS_enc]

end Counting.ProbePair
