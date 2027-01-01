module

public import SchubertCounting.LinearProgramming.Vectors.Search
public import Mathlib.Algebra.Field.Basic

/-!
# Fields with polynomial-time arithmetic on fixed-width codes

A `FPLinearAlgebra.FieldCode` is a family of fields `K z`, one for each input string `z`
(for example `𝔽_p` with `p` read from `z`), whose elements are written as strings of one width
`w z`, together with string functions for subtraction, multiplication, inversion and the zero
test that are polynomial-time and compute the field operations on codes. The context argument
of the string functions is the input `z`.

A matrix over `K z` on the rectangle `m × n` is written row by row, one code per entry
(`FPLinearAlgebra.FieldCode.matEnc`); a vector likewise (`FPLinearAlgebra.FieldCode.vecEnc`).

## Main definitions

* `FPLinearAlgebra.FieldCode`: a polynomial-time code of a family of fields.
* `FPLinearAlgebra.FieldCode.matEnc`, `FPLinearAlgebra.FieldCode.vecEnc`.

## Main results

* `FPLinearAlgebra.FieldCode.blockOf_matEnc`: reading an entry of an encoded matrix.
-/

@[expose] public section

namespace FPLinearAlgebra

open Complexity LinearProgramming

/-- **A polynomial-time code of a family of fields** `K z`: codes of width `w z`, and string
functions (with the context `z` as first argument) computing `a - b`, `a b`, `a⁻¹` and the test
`a = 0` on codes, in polynomial time. -/
structure FieldCode where
  /-- The field at the input `z`. -/
  K : List Bool → Type
  /-- The field structure. -/
  field : ∀ z, Field (K z)
  /-- Equality of field elements is decidable. -/
  decEq : ∀ z, DecidableEq (K z)
  /-- The width of the codes. -/
  w : List Bool → ℕ
  /-- The code of a field element. -/
  enc : (z : List Bool) → K z → List Bool
  /-- Subtraction on codes. -/
  sub : List Bool → List Bool → List Bool → List Bool
  /-- Multiplication on codes. -/
  mul : List Bool → List Bool → List Bool → List Bool
  /-- Inversion on codes (`0⁻¹ = 0`). -/
  inv : List Bool → List Bool → List Bool
  /-- The zero test on codes. -/
  isZero : List Bool → List Bool → Bool
  /-- The code of `0`. -/
  zero : List Bool → List Bool
  /-- The code of `1`. -/
  one : List Bool → List Bool
  /-- The width is a polynomial-time number. -/
  w_unary : UnaryFn w
  /-- Subtraction is polynomial-time. -/
  sub_FP : ∀ {C X Y : List Bool → List Bool}, C ∈ FP → X ∈ FP → Y ∈ FP →
    (fun q => sub (C q) (X q) (Y q)) ∈ FP
  /-- Multiplication is polynomial-time. -/
  mul_FP : ∀ {C X Y : List Bool → List Bool}, C ∈ FP → X ∈ FP → Y ∈ FP →
    (fun q => mul (C q) (X q) (Y q)) ∈ FP
  /-- Inversion is polynomial-time. -/
  inv_FP : ∀ {C X : List Bool → List Bool}, C ∈ FP → X ∈ FP → (fun q => inv (C q) (X q)) ∈ FP
  /-- The zero test is polynomial-time. -/
  isZero_FP : ∀ {C X : List Bool → List Bool}, C ∈ FP → X ∈ FP →
    (fun q => [isZero (C q) (X q)]) ∈ FP
  /-- The code of `0` is polynomial-time. -/
  zero_FP : zero ∈ FP
  /-- The code of `1` is polynomial-time. -/
  one_FP : one ∈ FP
  /-- Codes have width `w z`. -/
  length_enc : ∀ z a, (enc z a).length = w z
  /-- Subtraction computes `a - b`. -/
  sub_enc : ∀ z a b, sub z (enc z a) (enc z b) = enc z (a - b)
  /-- Multiplication computes `a b`. -/
  mul_enc : ∀ z a b, mul z (enc z a) (enc z b) = enc z (a * b)
  /-- Inversion computes `a⁻¹`. -/
  inv_enc : ∀ z a, inv z (enc z a) = enc z a⁻¹
  /-- The zero test decides `a = 0`. -/
  isZero_enc : ∀ z a, isZero z (enc z a) = decide (a = 0)
  /-- The code of `0`. -/
  zero_eq : ∀ z, zero z = enc z 0
  /-- The code of `1`. -/
  one_eq : ∀ z, one z = enc z 1

attribute [instance] FieldCode.field FieldCode.decEq

namespace FieldCode

variable (F : FieldCode)

/-- The code of the `m × n` rectangle of `M`, row by row. -/
def matEnc (z : List Bool) (M : ℕ → ℕ → F.K z) (m n : ℕ) : List Bool :=
  (List.range (m * n)).flatMap fun t => F.enc z (M (t / n) (t % n))

/-- The code of the vector `x 0, …, x (n - 1)`. -/
def vecEnc (z : List Bool) (x : ℕ → F.K z) (n : ℕ) : List Bool :=
  (List.range n).flatMap fun t => F.enc z (x t)

/-- An encoded matrix has `m n` codes. -/
@[simp] theorem length_matEnc (z : List Bool) (M : ℕ → ℕ → F.K z) (m n : ℕ) :
    (F.matEnc z M m n).length = m * n * F.w z :=
  length_flatMap_range_const _ _ _ fun _ => F.length_enc _ _

/-- An encoded vector has `n` codes. -/
@[simp] theorem length_vecEnc (z : List Bool) (x : ℕ → F.K z) (n : ℕ) :
    (F.vecEnc z x n).length = n * F.w z :=
  length_flatMap_range_const _ _ _ fun _ => F.length_enc _ _

/-- The row-major position of `(a, b)` recovers `a` and `b`. -/
theorem div_mod_pos {n a b : ℕ} (hb : b < n) : (a * n + b) / n = a ∧ (a * n + b) % n = b := by
  have hn : 0 < n := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- **Reading an entry** of an encoded matrix. -/
theorem blockOf_matEnc (z : List Bool) (M : ℕ → ℕ → F.K z) {m n a b : ℕ} (ha : a < m)
    (hb : b < n) : blockOf (F.w z) (F.matEnc z M m n) (a * n + b) = F.enc z (M a b) := by
  unfold matEnc
  rw [blockOf_flatMap (fun _ => F.length_enc _ _) _ _ (by nlinarith), (div_mod_pos hb).1,
    (div_mod_pos hb).2]

/-- **Reading an entry** of an encoded vector. -/
theorem blockOf_vecEnc (z : List Bool) (x : ℕ → F.K z) {n b : ℕ} (hb : b < n) :
    blockOf (F.w z) (F.vecEnc z x n) b = F.enc z (x b) :=
  blockOf_flatMap (fun _ => F.length_enc _ _) _ _ hb

/-- Matrices agreeing on the rectangle have the same code. -/
theorem matEnc_congr (z : List Bool) {M N : ℕ → ℕ → F.K z} {m n : ℕ}
    (h : ∀ a < m, ∀ b < n, M a b = N a b) : F.matEnc z M m n = F.matEnc z N m n := by
  unfold matEnc
  refine List.flatMap_congr fun t ht => ?_
  have ht' := List.mem_range.mp ht
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.mul_zero] at ht'; omega
    · exact h0
  rw [h _ ((Nat.div_lt_iff_lt_mul hn).mpr ht') _ (Nat.mod_lt _ hn)]

/-- The zero test agrees with `= 0` on codes. -/
theorem isZero_enc_iff (z : List Bool) (a : F.K z) : F.isZero z (F.enc z a) = true ↔ a = 0 := by
  rw [F.isZero_enc, decide_eq_true_iff]

/-- The zero test of a polynomial-time code is a polynomial-time predicate. -/
theorem isZero_fpPred {C X : List Bool → List Bool} (hC : C ∈ FP) (hX : X ∈ FP) :
    FPPred fun q => F.isZero (C q) (X q) = true :=
  ⟨fun q => F.isZero (C q) (X q), F.isZero_FP hC hX, fun _ => Iff.rfl⟩

end FieldCode

end FPLinearAlgebra
