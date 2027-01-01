module

public import SchubertCounting.Paper.CountingLabelSpace

/-!
# Deodhar products along a word (matrix form)

The dimension count in the proof of Proposition 2.28 (requiring either flag to lie outside its open
Deodhar component gives an incidence of dimension less than `N`) needs the complement of the chart
(2.25) in `𝓡_{z,a}` to be small. This is shown with the Deodhar decomposition, in matrix form. Along
a word, a *Deodhar product* multiplies at each letter `s_i` one of
* `P_{s_i}` (step `up`),
* the lower shear `I + E_{i+1,i}(t)` (step `stay`), the factor `y_i(q)` of Construction 2.22 at an
  omission,
* `(I + E_{i,i+1}(t)) P_{s_i}` (step `down`),
each `stay` and `down` step consuming one parameter. Moving the exchanges to the right gives
`P_σ · (product) = L · P_{σρ}` (`permBlock_mul_deodharProd`), where `ρ` is the product of the
`up` and `down` letters and `L` is the product of the conjugated shears (`deodharLower`). When the
steps are *valid* (a `stay` or `up` step only where the current permutation `σ` has `σ(i) < σ(i+1)`,
a `down` step only where `σ(i) > σ(i+1)`), `L` is lower unitriangular
(`isLowerUni_deodharLower`). The parameters are counted by
`deodharCount steps + #down + ℓ(σρ) = ℓ(σ) + |word|` (`deodharCount_add_length`).

Indices are zero-based (`Fin n`); the paper's `s_i` exchanges `i, i + 1` counted from `1`.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

/-- The kind of a step of a Deodhar product at a letter `s_i`: `up` multiplies `P_{s_i}`,
`stay` multiplies `I + E_{i+1,i}(t)`, and `down` multiplies `(I + E_{i,i+1}(t)) P_{s_i}`. -/
inductive DeodharStep
  | up
  | stay
  | down
  deriving DecidableEq

/-- The number of parameters of a list of steps: one at each `stay` and each `down` step. -/
def deodharCount (steps : List DeodharStep) : ℕ :=
  steps.count .stay + steps.count .down

/-- The product of the `up` and `down` letters (the final relative position). -/
def deodharPerm {n : ℕ} : List (Fin (n - 1)) → List DeodharStep → Equiv.Perm (Fin n)
  | [], _ => 1
  | _ :: _, [] => 1
  | i :: word, .up :: steps => adjSwap i * deodharPerm word steps
  | _ :: word, .stay :: steps => deodharPerm word steps
  | i :: word, .down :: steps => adjSwap i * deodharPerm word steps

/-- **Valid steps** from the permutation `σ`: `up` and `stay` only where `σ(i) < σ(i + 1)`,
`down` only where `σ(i + 1) < σ(i)`; the permutation is multiplied by `s_i` at `up` and `down`. -/
def DeodharValid {n : ℕ} : Equiv.Perm (Fin n) → List (Fin (n - 1)) → List DeodharStep → Prop
  | _, [], _ => True
  | _, _ :: _, [] => True
  | σ, i :: word, .up :: steps =>
      σ (letterLeft i) < σ (letterRight i) ∧ DeodharValid (σ * adjSwap i) word steps
  | σ, i :: word, .stay :: steps =>
      σ (letterLeft i) < σ (letterRight i) ∧ DeodharValid σ word steps
  | σ, i :: word, .down :: steps =>
      σ (letterRight i) < σ (letterLeft i) ∧ DeodharValid (σ * adjSwap i) word steps

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- **The Deodhar product** along a word: `P_{s_i}` at `up`, `I + E_{i+1,i}(t)` at `stay` and
`(I + E_{i,i+1}(t)) P_{s_i}` at `down`; the `j`th parameter (from `0`) is `q j`. -/
def deodharProd : List (Fin (n - 1)) → List DeodharStep → (ℕ → Q) → Matrix (Fin n) (Fin n) Q
  | [], _, _ => 1
  | _ :: _, [], _ => 1
  | i :: word, .up :: steps, q => permBlock (adjSwap i) * deodharProd word steps q
  | i :: word, .stay :: steps, q =>
      shear (letterRight i) (letterLeft i) (q 0) * deodharProd word steps fun j => q (j + 1)
  | i :: word, .down :: steps, q =>
      shear (letterLeft i) (letterRight i) (q 0) * permBlock (adjSwap i) *
        deodharProd word steps fun j => q (j + 1)

/-- The conjugated shears of a Deodhar product read from the permutation `σ`: the shear at a
`stay` step sits at `(σ(i+1), σ(i))`, the shear at a `down` step at `(σ(i), σ(i+1))`. -/
def deodharLower : Equiv.Perm (Fin n) → List (Fin (n - 1)) → List DeodharStep → (ℕ → Q) →
    Matrix (Fin n) (Fin n) Q
  | _, [], _, _ => 1
  | _, _ :: _, [], _ => 1
  | σ, i :: word, .up :: steps, q => deodharLower (σ * adjSwap i) word steps q
  | σ, i :: word, .stay :: steps, q =>
      shear (σ (letterRight i)) (σ (letterLeft i)) (q 0) *
        deodharLower σ word steps fun j => q (j + 1)
  | σ, i :: word, .down :: steps, q =>
      shear (σ (letterLeft i)) (σ (letterRight i)) (q 0) *
        deodharLower (σ * adjSwap i) word steps fun j => q (j + 1)

/-- **Moving the exchanges to the right**: `P_σ · (Deodhar product) = L · P_{σρ}`. -/
theorem permBlock_mul_deodharProd (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (steps : List DeodharStep) (q : ℕ → Q) :
    permBlock σ * deodharProd word steps q =
      deodharLower σ word steps q * permBlock (σ * deodharPerm word steps) := by
  induction word generalizing σ steps q with
  | nil => simp [deodharProd, deodharLower, deodharPerm]
  | cons i word ih =>
    cases steps with
    | nil => simp [deodharProd, deodharLower, deodharPerm]
    | cons s steps =>
      cases s with
      | up =>
        simp only [deodharProd, deodharLower, deodharPerm]
        rw [← Matrix.mul_assoc, permBlock_mul, ih, mul_assoc]
      | stay =>
        simp only [deodharProd, deodharLower, deodharPerm]
        rw [← Matrix.mul_assoc, permBlock_mul_shear, Matrix.mul_assoc, ih, Matrix.mul_assoc]
      | down =>
        simp only [deodharProd, deodharLower, deodharPerm]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, permBlock_mul_shear, Matrix.mul_assoc _
          (permBlock σ), permBlock_mul, Matrix.mul_assoc, ih]
        simp only [mul_assoc]

/-- **The conjugated shears are lower unitriangular** for valid steps. -/
theorem isLowerUni_deodharLower {σ : Equiv.Perm (Fin n)} {word : List (Fin (n - 1))}
    {steps : List DeodharStep} (h : DeodharValid σ word steps) (q : ℕ → Q) :
    IsLowerUni (deodharLower σ word steps q) := by
  induction word generalizing σ steps q with
  | nil => simpa [deodharLower] using isLowerUni_one
  | cons i word ih =>
    cases steps with
    | nil => simpa [deodharLower] using isLowerUni_one
    | cons s steps =>
      cases s with
      | up => exact ih h.2 q
      | stay => exact (isLowerUni_shear h.1 _).mul (ih h.2 _)
      | down => exact (isLowerUni_shear h.1 _).mul (ih h.2 _)

/-- The conjugated shears depend only on the parameters that are used. -/
theorem deodharLower_congr (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (steps : List DeodharStep) {q q' : ℕ → Q} (h : ∀ j, j < deodharCount steps → q j = q' j) :
    deodharLower σ word steps q = deodharLower σ word steps q' := by
  induction word generalizing σ steps q q' with
  | nil => simp [deodharLower]
  | cons i word ih =>
    cases steps with
    | nil => simp [deodharLower]
    | cons s steps =>
      cases s with
      | up => exact ih _ _ fun j hj => h j (by simpa [deodharCount] using hj)
      | stay =>
        simp only [deodharLower]
        rw [h 0 (by simp [deodharCount]), ih _ _ fun j hj => h (j + 1) (by
          simp only [deodharCount, List.count_cons] at hj ⊢; simp; omega)]
      | down =>
        simp only [deodharLower]
        rw [h 0 (by simp [deodharCount]), ih _ _ fun j hj => h (j + 1) (by
          simp only [deodharCount, List.count_cons] at hj ⊢; simp; omega)]

/-- `P_σ` has the entries `0` and `1`, which ring homomorphisms fix. -/
theorem permBlock_map {Q' : Type*} [Ring Q'] (f : Q →+* Q') (σ : Equiv.Perm (Fin n)) :
    (permBlock σ : Matrix (Fin n) (Fin n) Q).map f = permBlock σ := by
  ext r c
  simp only [Matrix.map_apply, permBlock_apply]
  split_ifs <;> simp

/-- **The conjugated shears commute with ring homomorphisms.** -/
theorem deodharLower_map {Q' : Type*} [Ring Q'] (f : Q →+* Q') (σ : Equiv.Perm (Fin n))
    (word : List (Fin (n - 1))) (steps : List DeodharStep) (q : ℕ → Q) :
    (deodharLower σ word steps q).map f = deodharLower σ word steps fun j => f (q j) := by
  induction word generalizing σ steps q with
  | nil => simp [deodharLower]
  | cons i word ih =>
    cases steps with
    | nil => simp [deodharLower]
    | cons s steps =>
      cases s with
      | up => exact ih _ _ _
      | stay =>
        simp only [deodharLower]
        rw [Matrix.map_mul, shear_map, ih]
      | down =>
        simp only [deodharLower]
        rw [Matrix.map_mul, shear_map, ih]

/-- **The parameter count**: along valid steps from `σ`,
`deodharCount + #down + ℓ(σρ) = ℓ(σ) + |word|`; so the parameters number `ℓ(a) - ℓ(z) - #down`
for a reduced word of `a` started at `σ = 1` and ending at `σρ = z`. -/
theorem deodharCount_add_length {σ : Equiv.Perm (Fin n)} {word : List (Fin (n - 1))}
    {steps : List DeodharStep} (h : DeodharValid σ word steps)
    (hlen : steps.length = word.length) :
    deodharCount steps + steps.count .down +
        (permutationCoxeterSystem n).length (σ * deodharPerm word steps) =
      (permutationCoxeterSystem n).length σ + word.length := by
  set cs := permutationCoxeterSystem n
  induction word generalizing σ steps with
  | nil =>
    cases steps with
    | nil => simp [deodharCount, deodharPerm]
    | cons s steps => simp at hlen
  | cons i word ih =>
    cases steps with
    | nil => simp at hlen
    | cons s steps =>
      have hlen' : steps.length = word.length := by simpa using hlen
      have hasc : ∀ τ : Equiv.Perm (Fin n), τ (letterLeft i) < τ (letterRight i) →
          cs.length (τ * adjSwap i) = cs.length τ + 1 := fun τ hτ => by
        rw [← simple_eq_adjSwap]
        exact cs.not_isRightDescent_iff.1 fun hd =>
          absurd ((isRightDescent_iff_letters τ i).1 hd) (not_lt.2 hτ.le)
      have hdesc : ∀ τ : Equiv.Perm (Fin n), τ (letterRight i) < τ (letterLeft i) →
          cs.length (τ * adjSwap i) + 1 = cs.length τ := fun τ hτ => by
        rw [← simple_eq_adjSwap]
        exact cs.isRightDescent_iff.1 ((isRightDescent_iff_letters τ i).2 hτ)
      cases s with
      | up =>
        have := ih h.2 hlen'
        have h1 := hasc σ h.1
        simp [deodharCount, deodharPerm, ← mul_assoc] at this ⊢
        omega
      | stay =>
        have := ih h.2 hlen'
        simp [deodharCount, deodharPerm] at this ⊢
        omega
      | down =>
        have := ih h.2 hlen'
        have h1 := hdesc σ h.1
        simp [deodharCount, deodharPerm, ← mul_assoc] at this ⊢
        omega

end Counting
