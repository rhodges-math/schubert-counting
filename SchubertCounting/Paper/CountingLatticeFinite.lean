import SchubertCounting.Paper.CountingLatticeProblem
import SchubertCounting.SkewFields.RightRank
import Mathlib.RingTheory.LaurentSeries
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Finite matrix evaluations (statement)

Computations in `𝔻((π))` are rational expressions in the letters `U_i` and the central `π`
(`RatExpr k (Option (Fin r))`, `none` being `π`), evaluated at costs `a` at the letters
`π^{a_i} U_i` and `π` (`compLetter`). Substituting generic `ℓ × ℓ` matrices for the `U_i` means
evaluating the same expressions in `Mat_ℓ(F_ℓ((π)))`, where `F_ℓ` is the field of rational
functions in the entries `X_{i,p,q}` of `r` generic matrices (`genLetter`). Generic commuting
parameters in the constants are covered by the fields `𝕜(Y)` (the constants are a finite field
`𝕜`, or the field `𝕜(Y)` of rational functions in finitely many commuting parameters over a
finite field).

`FiniteValues` states: for finitely many costs, finitely many matrices of such computations
defined in `𝔻((π))` and finitely many squares, there is a common size `ℓ ≥ 1` at which, for
every one of the costs,
* every expression is defined at the generic matrices (the indicated inverses are preserved);
* every nonzero entry `x` of order `o` becomes `π^o` times an integral matrix with invertible
  reduction (its leading coefficient becomes invertible);
* ranks are multiplied by `ℓ`;
* the order of the ordinary determinant of each evaluated square of determinant order `d` is
  `ℓ d`.
-/

namespace Counting

open SkewFields Matrix

variable {k : Type*} [Field k] {r : ℕ}

/-- The letters of computations in `𝔻((π))` at costs `a`: `U_i ↦ π^{a_i} U_i` and `π ↦ π`. -/
noncomputable def compLetter (a : Fin r → ℤ) : Option (Fin r) → Laur (SkewD k r)
  | some i => letterL k r a i
  | none => piPow 1

/-- The field `F_ℓ` of rational functions in the entries of `r` generic `ℓ × ℓ` matrices. -/
abbrev GenField (k : Type*) [Field k] (r ℓ : ℕ) : Type _ :=
  FractionRing (MvPolynomial (Fin r × Fin ℓ × Fin ℓ) k)

/-- The letters at generic matrices and costs `a`: `U_i ↦ π^{a_i} X_i` with `X_i` the generic
matrix, and `π ↦ π I_ℓ`, in `Mat_ℓ(F_ℓ((π)))`. -/
noncomputable def genLetter (ℓ : ℕ) (a : Fin r → ℤ) :
    Option (Fin r) → Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField k r ℓ))
  | some i => fun p q => HahnSeries.single (a i)
      (algebraMap (MvPolynomial (Fin r × Fin ℓ × Fin ℓ) k) (GenField k r ℓ)
        (MvPolynomial.X (i, p, q)))
  | none => diagonal fun _ => HahnSeries.single 1 1

/-- A matrix of `ℓ × ℓ` blocks as a matrix of size `mℓ × nℓ`. -/
def flatMat {m n ℓ : Type*} {T : Type*} (M : Matrix m n (Matrix ℓ ℓ T)) :
    Matrix (m × ℓ) (n × ℓ) T := fun p q => M p.1 q.1 p.2 q.2

/-- The conclusions of `FiniteValues` at size `ℓ` and costs `a`, for matrices `E t` and squares
`S u` of computations. -/
def FiniteValuesAt (ℓ : ℕ) (a : Fin r → ℤ) {κ κ' : Type*} {m n : κ → ℕ} {q : κ' → ℕ}
    (E : (t : κ) → Matrix (Fin (m t)) (Fin (n t)) (RatExpr k (Option (Fin r))))
    (S : (u : κ') → Matrix (Fin (q u)) (Fin (q u)) (RatExpr k (Option (Fin r)))) : Prop :=
  let c := constL k r
  let X := compLetter (k := k) a
  let cℓ := algebraMap k (Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField k r ℓ)))
  let Xℓ := genLetter (k := k) ℓ a
  (∀ t i j, ∃ y, (E t i j).Eval cℓ Xℓ y) ∧
  (∀ t i j x y (o : ℤ), (E t i j).Eval c X x → (E t i j).Eval cℓ Xℓ y → ordL x = o →
    (∀ p p', ∀ u < o, (y p p').coeff u = 0) ∧ (y.map fun z => z.coeff o).det ≠ 0) ∧
  (∀ t (M : Matrix (Fin (m t)) (Fin (n t)) (Laur (SkewD k r)))
    (Mℓ : Matrix (Fin (m t)) (Fin (n t)) (Matrix (Fin ℓ) (Fin ℓ) _)),
    (∀ i j, (E t i j).Eval c X (M i j)) → (∀ i j, (E t i j).Eval cℓ Xℓ (Mℓ i j)) →
      rightRank M * ℓ = (flatMat Mℓ).rank) ∧
  (∀ u (M : Matrix (Fin (q u)) (Fin (q u)) (Laur (SkewD k r)))
    (Mℓ : Matrix (Fin (q u)) (Fin (q u)) (Matrix (Fin ℓ) (Fin ℓ) _)) (d : ℤ),
    (∀ i j, (S u i j).Eval c X (M i j)) → (∀ i j, (S u i j).Eval cℓ Xℓ (Mℓ i j)) →
      IsOrdDet M d → (flatMat Mℓ).det ≠ 0 ∧ (flatMat Mℓ).det.order = ℓ * d)

/-- **Finite matrix evaluations.** For a field of constants `k` that is finite, or
`k ≅ 𝕜(Y)` the field of rational functions in finitely many commuting parameters `Y` over a
finite field `𝕜`, finitely many computations in `𝔻((π))` (the matrices `E t`, the squares
`S u`), defined at each of finitely many costs `a ∈ A`, admit a common size `ℓ ≥ 1` of generic
matrices at which all conclusions of `FiniteValuesAt` hold for every `a ∈ A`. -/
def FiniteValues : Prop :=
  ∀ (k : Type) [Field k], (Finite k ∨ ∃ (𝕜 σ : Type) (_ : Field 𝕜) (_ : Finite 𝕜)
    (_ : Finite σ), Nonempty (k ≃+* FractionRing (MvPolynomial σ 𝕜))) →
  ∀ (r : ℕ) (A : Finset (Fin r → ℤ)) (κ κ' : Type) [Fintype κ]
    [Fintype κ'] (m n : κ → ℕ) (q : κ' → ℕ)
    (E : (t : κ) → Matrix (Fin (m t)) (Fin (n t)) (RatExpr k (Option (Fin r))))
    (S : (u : κ') → Matrix (Fin (q u)) (Fin (q u)) (RatExpr k (Option (Fin r)))),
    (∀ a ∈ A, (∀ t i j, ∃ x, (E t i j).Eval (constL k r) (compLetter a) x) ∧
      ∀ u i j, ∃ x, (S u i j).Eval (constL k r) (compLetter a) x) →
    ∃ ℓ : ℕ, 0 < ℓ ∧ ∀ a ∈ A, FiniteValuesAt ℓ a E S

end Counting
