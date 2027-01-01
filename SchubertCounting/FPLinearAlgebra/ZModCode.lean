module

public import SchubertCounting.FPLinearAlgebra.FieldCode
public import SchubertCounting.FPLinearAlgebra.GaussJordanEchelon
public import Mathlib.Algebra.Field.ZMod

/-!
# The prime fields with unary codes

For a polynomial-time number `P z` that is prime for every input `z` (the prime written in
unary), the field `𝔽_p = ZMod (P z)` has the code
`FPLinearAlgebra.zmodCode`: the element with representative `x < p` is written
`1^x 0^(p - x)` (`FPLinearAlgebra.ucode`), and the operations are computed on representatives
with unary arithmetic; the inverse is found by searching the representatives
(`FPLinearAlgebra.inv_search`). All operations are polynomial in `p`.

## Main definitions

* `FPLinearAlgebra.ucode`, `FPLinearAlgebra.uval`: unary codes and their values.
* `FPLinearAlgebra.zmodCode P hP hprime`: the code of the fields `ZMod (P z)`.
-/

@[expose] public section

namespace FPLinearAlgebra

open Complexity LinearProgramming

/-- The unary code of `x` of width `p`: `x` ones, then `p - x` zeros. -/
def ucode (p x : ℕ) : List Bool := List.replicate x true ++ List.replicate (p - x) false

/-- The value of a unary code: the length of its leading run of ones. -/
def uval (c : List Bool) : ℕ := (c.takeWhile id).length

/-- Reading a unary code gives its value. -/
theorem uval_ucode (p x : ℕ) : uval (ucode p x) = x := by
  unfold uval ucode
  generalize p - x = k
  induction x with
  | zero => cases k <;> simp
  | succ x ih => simp [List.replicate_succ]

/-- A unary code of a value at most `p` has width `p`. -/
theorem length_ucode {p x : ℕ} (h : x ≤ p) : (ucode p x).length = p := by
  simp [ucode]; omega

/-- Unary codes of polynomial-time numbers are polynomial-time. -/
theorem ucode_FP {Pp Xx : List Bool → ℕ} (hP : UnaryFn Pp) (hX : UnaryFn Xx) :
    (fun q => ucode (Pp q) (Xx q)) ∈ FP :=
  Cobham.appendFn_mem_FP (hX.replicate_mem_FP true) ((hP.sub hX).replicate_mem_FP false)

/-- The value of a polynomial-time string is a polynomial-time number. -/
theorem uval_unary {X : List Bool → List Bool} (hX : X ∈ FP) : UnaryFn fun q => uval (X q) :=
  UnaryFn.leadingTrueLength hX

/-- **The inverse by search**: the first `c < p` with `a c ≡ 1`, reduced mod `p`, is the
representative of `a⁻¹` (and `0` for `a = 0`). -/
theorem inv_search {p : ℕ} [hp : Fact p.Prime] (a : ZMod p) :
    firstIdx (fun c => a.val * c % p = 1) p % p = a⁻¹.val := by
  have hp1 : 1 < p := hp.out.one_lt
  have : Fact (1 < p) := ⟨hp1⟩
  by_cases ha : a = 0
  · subst ha
    rw [firstIdx_eq_of le_rfl (fun k _ => by simp [ZMod.val_zero]) fun h => absurd h
      (lt_irrefl p), Nat.mod_self, inv_zero, ZMod.val_zero]
  · have hlt := ZMod.val_lt a⁻¹
    have hmul : a.val * a⁻¹.val % p = 1 := by
      rw [← ZMod.val_mul, mul_inv_cancel₀ ha, ZMod.val_one]
    rw [firstIdx_eq_of hlt.le (fun k hk hk1 => ?_) fun _ => hmul, Nat.mod_eq_of_lt hlt]
    have hkp : k < p := by omega
    have h1 : a * (k : ZMod p) = 1 := by
      apply ZMod.val_injective
      rw [ZMod.val_mul, ZMod.val_natCast_of_lt hkp, hk1, ZMod.val_one]
    have h2 : (k : ZMod p) = a⁻¹ := by
      rw [← one_mul (k : ZMod p), ← inv_mul_cancel₀ ha, mul_assoc, h1, mul_one]
    have := congrArg ZMod.val h2
    rw [ZMod.val_natCast_of_lt hkp] at this
    omega

/-- The representative of a difference. -/
theorem val_sub_eq {p : ℕ} [NeZero p] (a b : ZMod p) :
    (a - b).val = (a.val + (p - b.val)) % p := by
  rw [← ZMod.val_natCast]
  congr 1
  rw [Nat.cast_add, Nat.cast_sub (ZMod.val_lt b).le, ZMod.natCast_self, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]
  ring

variable (P : List Bool → ℕ) (hP : UnaryFn P) (hprime : ∀ z, (P z).Prime)

/-- **The code of the prime fields `ZMod (P z)`** by unary representatives. -/
def zmodCode : FieldCode where
  K z := ZMod (P z)
  field z := haveI : Fact (P z).Prime := ⟨hprime z⟩; inferInstance
  decEq z := ZMod.decidableEq (P z)
  w := P
  enc z a := ucode (P z) a.val
  sub z x y := ucode (P z) ((uval x + (P z - uval y)) % P z)
  mul z x y := ucode (P z) (uval x * uval y % P z)
  inv z x := ucode (P z) (firstIdx (fun c => uval x * c % P z = 1) (P z) % P z)
  isZero _ x := decide (uval x = 0)
  zero z := ucode (P z) 0
  one z := ucode (P z) (1 % P z)
  w_unary := hP
  sub_FP hC hX hY := ucode_FP (hP.comp hC) (((uval_unary hX).add ((hP.comp hC).sub
    (uval_unary hY))).mod (hP.comp hC))
  mul_FP hC hX hY := ucode_FP (hP.comp hC) (((uval_unary hX).mul (uval_unary hY)).mod
    (hP.comp hC))
  inv_FP {C X} hC hX := ucode_FP (hP.comp hC) ((UnaryFn.firstIdx_of_iff (hP.comp hC)
    (r := fun y => uval (X (pairFst y)) * (pairSnd y).length % P (C (pairFst y)) = 1)
    (FPPred.eq (((uval_unary (mem_FP_comp pairFst_mem_FP hX)).mul UnaryFn.idx).mod
      ((hP.comp hC).comp pairFst_mem_FP)) (UnaryFn.const 1))
    fun q c _ => by simp only [pairFst_pair, pairSnd_pair, List.length_replicate]).mod
      (hP.comp hC))
  isZero_FP hC hX := (FPPred.eq (uval_unary hX) (UnaryFn.const 0)).flag_mem_FP
  zero_FP := ucode_FP hP (UnaryFn.const 0)
  one_FP := ucode_FP hP ((UnaryFn.const 1).mod hP)
  length_enc z a := by
    have : NeZero (P z) := ⟨(hprime z).ne_zero⟩
    exact length_ucode (ZMod.val_lt a).le
  sub_enc z a b := by
    have : NeZero (P z) := ⟨(hprime z).ne_zero⟩
    simp only [uval_ucode]
    rw [val_sub_eq a b]
  mul_enc z a b := by
    simp only [uval_ucode]
    rw [← ZMod.val_mul]
  inv_enc z a := by
    have : Fact (P z).Prime := ⟨hprime z⟩
    simp only [uval_ucode]
    rw [inv_search a]
  isZero_enc z a := by
    simp only [uval_ucode, ZMod.val_eq_zero]
  zero_eq z := by
    simp only [ZMod.val_zero]
  one_eq z := by
    rw [← ZMod.val_one_eq_one_mod]

end FPLinearAlgebra
