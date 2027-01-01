module

public import SchubertCounting.Paper.CountingValuedChartUnique
public import SchubertCounting.Paper.CountingDeodharPrefixBruhat
public import SchubertCounting.Paper.CountingWordsCoxeter
public import SchubertCounting.BruhatIntervals.Words.Subword

/-! # Positional parameters for Deodhar products

A Deodhar product along a word multiplies at each letter `s_i` one of `P_{s_i}`,
`I + tE_{i+1,i}` and `(I + tE_{i,i+1}) P_{s_i}`. Here every position carries its own
parameter, which is ignored at a selected ascent. Every prefix of the positional product is the
corresponding prefix of the Deodhar product that consumes the parameters in order
(`positionProd_take_eq`, `deodharProd_take_eq`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {D : Type*} [DivisionRing D]

namespace MarshRietsch

/-- The factor at one letter: `P_{s_i}` at `up`, `I + tE_{i+1,i}` at `stay`, and
`(I + tE_{i,i+1}) P_{s_i}` at `down`. -/
def stepMatrix (i : Fin (n - 1)) (s : DeodharStep) (t : D) : Matrix (Fin n) (Fin n) D :=
  match s with
  | .up => permBlock (adjSwap i)
  | .stay => shear (letterRight i) (letterLeft i) t
  | .down => shear (letterLeft i) (letterRight i) t * permBlock (adjSwap i)

/-- The product of the factors along a word, the factor at position `j` using `p j`. -/
def positionProd : List (Fin (n - 1)) → List DeodharStep → (ℕ → D) → Matrix (Fin n) (Fin n) D
  | [], _, _ => 1
  | _ :: _, [], _ => 1
  | i :: word, s :: steps, p => stepMatrix i s (p 0) * positionProd word steps fun j => p (j + 1)

/-- The parameters at the `stay` and `down` positions, listed in order. -/
def compressParams : List DeodharStep → (ℕ → D) → ℕ → D
  | [], p => p
  | .up :: steps, p => compressParams steps fun j => p (j + 1)
  | .stay :: steps, p => consParam (p 0) (compressParams steps fun j => p (j + 1))
  | .down :: steps, p => consParam (p 0) (compressParams steps fun j => p (j + 1))

/-- A list of parameters placed at the `stay` and `down` positions, with `0` at `up`. -/
def expandParams : List DeodharStep → (ℕ → D) → ℕ → D
  | [], _ => fun _ => 0
  | .up :: steps, q => consParam 0 (expandParams steps q)
  | .stay :: steps, q => consParam (q 0) (expandParams steps fun j => q (j + 1))
  | .down :: steps, q => consParam (q 0) (expandParams steps fun j => q (j + 1))

omit [DivisionRing D] in
/-- The first entry of a list with a prepended parameter. -/
@[simp] theorem consParam_apply_zero (t : D) (q : ℕ → D) : consParam t q 0 = t := by
  simp [consParam]

omit [DivisionRing D] in
/-- The later entries of a list with a prepended parameter. -/
@[simp] theorem consParam_apply_succ (t : D) (q : ℕ → D) (j : ℕ) :
    consParam t q (j + 1) = q j := by
  simp [consParam]

/-- Each prefix of a positional product is the prefix of the Deodhar product with the
parameters of the `stay` and `down` positions listed in order. -/
theorem positionProd_take_eq (word : List (Fin (n - 1))) (steps : List DeodharStep)
    (p : ℕ → D) (k : ℕ) :
    positionProd (word.take k) (steps.take k) p =
      deodharProd (word.take k) (steps.take k) (compressParams steps p) := by
  induction word generalizing steps p k with
  | nil => simp [positionProd, deodharProd]
  | cons i word ih =>
    cases k with
    | zero => simp [positionProd, deodharProd]
    | succ k =>
      cases steps with
      | nil => simp [positionProd, deodharProd]
      | cons s steps =>
        cases s <;>
          simp only [List.take_succ_cons, positionProd, deodharProd, compressParams,
            stepMatrix, consParam_apply_zero, consParam_apply_succ, ih]

/-- A positional product is the Deodhar product with the listed parameters. -/
theorem positionProd_eq (word : List (Fin (n - 1))) (steps : List DeodharStep) (p : ℕ → D) :
    positionProd word steps p = deodharProd word steps (compressParams steps p) := by
  have h := positionProd_take_eq word steps p (word.length + steps.length)
  rwa [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h

/-- Each prefix of a Deodhar product is the prefix of the positional product with the
parameters placed at their positions. -/
theorem deodharProd_take_eq (word : List (Fin (n - 1))) (steps : List DeodharStep)
    (q : ℕ → D) (k : ℕ) :
    deodharProd (word.take k) (steps.take k) q =
      positionProd (word.take k) (steps.take k) (expandParams steps q) := by
  induction word generalizing steps q k with
  | nil => simp [positionProd, deodharProd]
  | cons i word ih =>
    cases k with
    | zero => simp [positionProd, deodharProd]
    | succ k =>
      cases steps with
      | nil => simp [positionProd, deodharProd]
      | cons s steps =>
        cases s <;>
          simp only [List.take_succ_cons, positionProd, deodharProd, expandParams,
            stepMatrix, consParam_apply_zero, consParam_apply_succ, ih]

/-- A Deodhar product is the positional product with the parameters at their positions. -/
theorem deodharProd_eq (word : List (Fin (n - 1))) (steps : List DeodharStep) (q : ℕ → D) :
    deodharProd word steps q = positionProd word steps (expandParams steps q) := by
  have h := deodharProd_take_eq word steps q (word.length + steps.length)
  rwa [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h

/-- An `up` step consumes no parameter. -/
@[simp] theorem deodharCount_cons_up (steps : List DeodharStep) :
    deodharCount (.up :: steps) = deodharCount steps := by
  simp [deodharCount]

/-- A `stay` step consumes one parameter. -/
@[simp] theorem deodharCount_cons_stay (steps : List DeodharStep) :
    deodharCount (.stay :: steps) = deodharCount steps + 1 := by
  simp [deodharCount]
  omega

/-- A `down` step consumes one parameter. -/
@[simp] theorem deodharCount_cons_down (steps : List DeodharStep) :
    deodharCount (.down :: steps) = deodharCount steps + 1 := by
  simp [deodharCount]
  omega

/-- Valid steps remain valid on every prefix of the word. -/
theorem deodharValid_take {word : List (Fin (n - 1))} {steps : List DeodharStep}
    {σ : Equiv.Perm (Fin n)} (h : DeodharValid σ word steps) (j : ℕ) :
    DeodharValid σ (word.take j) (steps.take j) := by
  induction j generalizing σ word steps with
  | zero => trivial
  | succ j ih =>
    cases word with
    | nil => cases steps <;> simp [DeodharValid] at h ⊢
    | cons i w =>
      cases steps with
      | nil => simp [DeodharValid]
      | cons s st =>
        cases s <;> exact ⟨h.1, ih h.2⟩

/-- Every factor has a left inverse. -/
theorem exists_stepMatrix_leftInv (i : Fin (n - 1)) (s : DeodharStep) (t : D) :
    ∃ F : Matrix (Fin n) (Fin n) D, F * stepMatrix i s t = 1 := by
  cases s with
  | up => exact ⟨permBlock (adjSwap i), permBlock_adjSwap_mul_self i⟩
  | stay =>
    refine ⟨shear (letterRight i) (letterLeft i) (-t), ?_⟩
    rw [stepMatrix, shear_mul_shear (letterLeft_ne_letterRight i).symm, neg_add_cancel,
      shear_zero]
  | down =>
    refine ⟨permBlock (adjSwap i) * shear (letterLeft i) (letterRight i) (-t), ?_⟩
    rw [stepMatrix, ← Matrix.mul_assoc, Matrix.mul_assoc (permBlock _),
      shear_mul_shear (letterLeft_ne_letterRight i), neg_add_cancel, shear_zero, Matrix.mul_one,
      permBlock_adjSwap_mul_self]

/-- Every positional product has a left inverse. -/
theorem exists_positionProd_leftInv (word : List (Fin (n - 1))) (steps : List DeodharStep)
    (p : ℕ → D) : ∃ F : Matrix (Fin n) (Fin n) D, F * positionProd word steps p = 1 := by
  induction word generalizing steps p with
  | nil => exact ⟨1, by simp [positionProd]⟩
  | cons i word ih =>
    cases steps with
    | nil => exact ⟨1, by simp [positionProd]⟩
    | cons s steps =>
      obtain ⟨F, hF⟩ := ih steps fun j => p (j + 1)
      obtain ⟨G, hG⟩ := exists_stepMatrix_leftInv i s (p 0)
      refine ⟨F * G, ?_⟩
      rw [positionProd, Matrix.mul_assoc, ← Matrix.mul_assoc G, hG, Matrix.one_mul, hF]

end MarshRietsch

end Counting
