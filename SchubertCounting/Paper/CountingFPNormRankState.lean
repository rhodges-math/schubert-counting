module

public import SchubertCounting.Paper.CountingFPNormRankSubst

/-!
# Fixed-width substitution states

The header stores the current tensor size. Each body holds the coefficients of the
substitution, padded to the width for the largest permitted size.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open Matrix FPLinearAlgebra Complexity LinearProgramming SkewFP

variable (F : FieldCode) (z : List Bool)

/-- The length of the code of a substitution. -/
def subLen (e h : ℕ) : ℕ := e * (h * h) * F.w z

/-- The code of a substitution has length `subLen`. -/
@[simp] theorem length_subCode {e h : ℕ} (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z)) :
    (subCode F z e h Y).length = subLen F z e h :=
  length_flatMap_range_const _ _ _ (fun _ => F.length_enc _ _)

/-- The code length of a substitution is monotone in the matrix size. -/
theorem subLen_mono {e h U : ℕ} (hh : h ≤ U) : subLen F z e h ≤ subLen F z e U :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hh hh))

/-- The fixed width for a state of tensor size at most the capacity. -/
def stateLen (e U : ℕ) : ℕ := U + 1 + subLen F z e U

/-- Write the size header and fixed-width payload. -/
def packSubS (e U h : ℕ) (ys : List Bool) : List Bool :=
  ucode (U + 1) (min h U) ++ fitTo (subLen F z e U) ys

/-- Read the size header. -/
def subSizeS (state : List Bool) : ℕ := uval state

/-- Extract the coefficients of a stored substitution at the given size. -/
def subDataS (e U h : ℕ) (state : List Bool) : List Bool :=
  (state.drop (U + 1)).take (subLen F z e h)

/-- A packed state has the fixed width `stateLen`. -/
@[simp] theorem length_packSubS (e U h : ℕ) (ys : List Bool) :
    (packSubS F z e U h ys).length = stateLen F z e U := by
  rw [packSubS, List.length_append, length_fitTo, length_ucode (by omega)]
  rfl

/-- The size header reads back the packed size. -/
theorem subSizeS_pack (e U h : ℕ) (ys : List Bool) (hh : h ≤ U) :
    subSizeS (packSubS F z e U h ys) = h := by
  rw [subSizeS, packSubS, Nat.min_eq_left hh, uval_ucode_append (by omega)]

/-- Reading the payload returns the original substitution code. -/
theorem subDataS_pack {e U h : ℕ} (hh : h ≤ U) (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z)) :
    subDataS F z e U h (packSubS F z e U h (subCode F z e h Y)) = subCode F z e h Y := by
  have hlen := length_subCode F z Y
  have hcap := subLen_mono F z (e := e) hh
  rw [subDataS, packSubS, List.drop_left' (length_ucode (by omega)), fitTo, List.take_take,
    Nat.min_eq_left hcap, List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le]

variable {F z}

/-- The coefficient payload width is polynomial-time in unary. -/
theorem subLen_unary {Z : List Bool → List Bool} {E H : List Bool → ℕ} (hZ : Z ∈ FP)
    (hE : UnaryFn E) (hH : UnaryFn H) : UnaryFn fun q => subLen F (Z q) (E q) (H q) :=
  (hE.mul (hH.mul hH)).mul (F.w_unary.comp hZ)

/-- The state width is polynomial-time in unary. -/
theorem stateLen_unary {Z : List Bool → List Bool} {E U : List Bool → ℕ} (hZ : Z ∈ FP)
    (hE : UnaryFn E) (hU : UnaryFn U) : UnaryFn fun q => stateLen F (Z q) (E q) (U q) :=
  (hU.add (UnaryFn.const 1)).add (subLen_unary hZ hE hU)

/-- A packed substitution state is polynomial-time. -/
theorem packSubS_FP {Z Ys : List Bool → List Bool} {E U H : List Bool → ℕ}
    (hZ : Z ∈ FP) (hYs : Ys ∈ FP) (hE : UnaryFn E) (hU : UnaryFn U) (hH : UnaryFn H) :
    (fun q => packSubS F (Z q) (E q) (U q) (H q) (Ys q)) ∈ FP :=
  Cobham.appendFn_mem_FP (ucode_FP (hU.add (UnaryFn.const 1)) (hH.min hU))
    (fitTo_mem_FP (subLen_unary hZ hE hU) hYs)

/-- The size header has a polynomial-time unary decoder. -/
theorem subSizeS_unary {S : List Bool → List Bool} (hS : S ∈ FP) :
    UnaryFn fun q => subSizeS (S q) :=
  uval_unary hS

/-- Reading the coefficient payload is polynomial-time. -/
theorem subDataS_FP {Z S : List Bool → List Bool} {E U H : List Bool → ℕ}
    (hZ : Z ∈ FP) (hS : S ∈ FP) (hE : UnaryFn E) (hU : UnaryFn U) (hH : UnaryFn H) :
    (fun q => subDataS F (Z q) (E q) (U q) (H q) (S q)) ∈ FP :=
  take_mem_FP (drop_mem_FP hS (hU.add (UnaryFn.const 1))) (subLen_unary hZ hE hH)

end FPNormRank

end Counting

