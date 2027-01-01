module

public import SchubertCounting.Paper.CountingCoeffPathPointFactorValue
public import SchubertCounting.Paper.CountingCoeffPathSeeds

/-!
# The matrices represented by legal path factor indices

A nonterminal factor inserts a coefficient between two inverse blocks. A
terminal factor is an inverse block on its own. Every allowed coefficient and
copy pair has a corresponding numbered factor.
-/

@[expose] public section

namespace Counting

open SkewFields FPLinearAlgebra SkewFP Matrix

variable {F : FieldCode} {z : List Bool} {s g h d : ℕ}
  (S : LinSystem (F.K z) (Fin (g + h)) (Fin s) (Fin 1) (Fin 1))
  (w : Fin g → ℤ)

local notation "E" => SeriesField (F.K z) (Fin g) w

/-- The coefficient at a factor index below the terminal block. -/
def coeffPointFactorCoefficient (h d i : ℕ) (hi : i < coeffPathTerminal h d) : Option (Fin h) :=
  finSuccEquiv h ⟨i / (d * d), div_lt_of_lt_mul' hi⟩

private theorem coeffPointLetterValue_slot (f : Fin (h + 1)) :
    coeffPointLetterValue S w f.val = coeffPointPencil S w (finSuccEquiv h f) := by
  refine Fin.cases ?_ (fun j => ?_) f
  · exact coeffPointLetterValue_zero S w
  · exact coeffPointLetterValue_succ S w j

/-- The value of a nonterminal factor is the corresponding coefficient and
inverse block, in the order used by the chosen orientation. -/
theorem coeffPointFactorValue_move
    (A : Matrix (Fin s × Fin d) (Fin s × Fin d) E) (i : ℕ) (hd : 0 < d)
    (hi : i < coeffPathTerminal h d) (reverse : Bool) :
    let C := coeffPointPencil S w (coeffPointFactorCoefficient h d i hi)
    let B := copyBlock A (coeffPointFactorA d i hd) (coeffPointFactorB d i hd)
    coeffPointFactorValue S w A i hd reverse = if reverse then C * B else B * C := by
  have he := coeffPointLetterValue_slot S w ⟨i / (d * d), div_lt_of_lt_mul' hi⟩
  unfold coeffPointFactorValue coeffPointFactorCoefficient
  dsimp only
  rw [he]

/-- The value of a terminal factor is just its inverse copy block. -/
theorem coeffPointFactorValue_terminal
    (A : Matrix (Fin s × Fin d) (Fin s × Fin d) E) (i : ℕ) (hd : 0 < d)
    (hl : coeffPathTerminal h d ≤ i) (hu : i < coeffPathAlphabet h d) (reverse : Bool) :
    coeffPointFactorValue S w A i hd reverse =
      copyBlock A (coeffPointFactorA d i hd) (coeffPointFactorB d i hd) := by
  have hp : 0 < d * d := Nat.mul_pos hd hd
  have h₁ : h + 1 ≤ i / (d * d) := (Nat.le_div_iff_mul_le hp).2 hl
  have h₂ : i / (d * d) < h + 2 := div_lt_of_lt_mul' hu
  have he : i / (d * d) = h + 1 := by omega
  simp [coeffPointFactorValue, he, coeffPointLetterValue_terminal]

/-- Pack a coefficient slot and two inverse-block coordinates into one index. -/
def coeffPointFactorNumber (d : ℕ) (f : ℕ) (a b : Fin d) : ℕ :=
  f * (d * d) + (a.val * d + b.val)

/-- The coefficient number is recovered by integer division. -/
theorem coeffPointFactorNumber_div (f : ℕ) (a b : Fin d) :
    coeffPointFactorNumber d f a b / (d * d) = f :=
  (FieldCode.div_mod_pos (a := f) (mk_lt_mul a.isLt b.isLt)).1

/-- The pair of copy indices is recovered by quotient and remainder. -/
theorem coeffPointFactorNumber_copies (f : ℕ) (a b : Fin d) (hd : 0 < d) :
    coeffPointFactorA d (coeffPointFactorNumber d f a b) hd = a ∧
    coeffPointFactorB d (coeffPointFactorNumber d f a b) hd = b := by
  have h₁ := (FieldCode.div_mod_pos (a := f) (mk_lt_mul a.isLt b.isLt)).2
  have h₂ := FieldCode.div_mod_pos (a := a.val) b.isLt
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩
  · change (coeffPointFactorNumber d f a b) % (d * d) / d = a.val
    rw [coeffPointFactorNumber, h₁, h₂.1]
  · change (coeffPointFactorNumber d f a b) % (d * d) % d = b.val
    rw [coeffPointFactorNumber, h₁, h₂.2]

/-- An index with coefficient number below a bound is below its corresponding block. -/
theorem coeffPointFactorNumber_lt {f bound : ℕ} (a b : Fin d) (hf : f < bound) :
    coeffPointFactorNumber d f a b < bound * (d * d) :=
  mk_lt_mul hf (mk_lt_mul a.isLt b.isLt)

/-- Writing a block-numbered factor produces exactly the intended signed-slot number. -/
def coeffPointFactorLetter (f : Fin (h + 2)) (a b : Fin d) :
    Fin (coeffPathAlphabet h d) × Bool :=
  let i := coeffPointFactorNumber d f.val a b
  have hi : i < coeffPathAlphabet h d := coeffPointFactorNumber_lt a b f.isLt
  letOf i (by omega)

/-- The index of the letter of a block-numbered factor is its packed slot number. -/
@[simp] theorem coeffPointFactorLetter_index (f : Fin (h + 2)) (a b : Fin d) :
    letIdx (coeffPointFactorLetter f a b) = coeffPointFactorNumber d f.val a b :=
by
  simp only [coeffPointFactorLetter, CanonFP.letIdx_letOf]

end Counting
