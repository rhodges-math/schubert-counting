module

public import SchubertCounting.Paper.CountingSquareTestGeneric

/-! # Generic matrices and the rank loss of a shrunk subspace (Lemma 7.38)

For `m₀ = l + 1` letters and a size `h`, `uniGeneric E l h` is the tuple
`𝖦 = (𝖦_1, …, 𝖦_{m₀-1})` of `h × h` matrices whose entries are independent central
indeterminates over `E` (the variables `(i, p, q)` of `E(𝖦) = Frac E (FoldedPassiveVar l h)`).
For an affine pencil `A` with coefficients `A_0, …, A_{m₀-1}` (`A none = A_0`) and a tuple `S` of
`h × h` matrices over a division ring receiving `E`,
`uniEval φ A S = A(S) = A_0 ⊗ Id_h + ∑_{i=1}^{m₀-1} A_i ⊗ S_i` (rows and columns `(p, r)`, the
coefficient index first).

* `dimension_loss_rank_at`: Lemma 7.38 with (7.39), `rank A(𝖦) ≤ (a - b₀) h` over `E(𝖦)`;
* `not_isUnit_generic_of_loss`: a shrunk subspace over a division ring containing `E` makes
  `A(𝖦)` singular for every `h ≥ 1`.
-/

@[expose] public section

namespace Counting

open CentralMultivar Matrix Module SkewFields FixedJoin

noncomputable section

variable {E : Type*} [DivisionRing E] {l a : ℕ}

/-- The tuple `𝖦 = (𝖦_1, …, 𝖦_{m₀-1})` of `h × h` matrices over `E(𝖦)` whose entries are the
independent central indeterminates `(i, p, q)`. -/
def uniGeneric (E : Type*) [DivisionRing E] (l h : ℕ) :
    Fin l → Matrix (Fin h) (Fin h) (Frac E (FoldedPassiveVar l h)) :=
  fun i => Matrix.of fun p q => ofPoly (AddMonoidAlgebra.single (Finsupp.single (i, p, q) 1) 1)

/-- The evaluation `A(S) = A_0 ⊗ Id_h + ∑_{i=1}^{m₀-1} A_i ⊗ S_i` of an affine pencil at a
tuple `S` of `h × h` matrices over a division ring receiving the coefficients by `φ`. -/
def uniEval {R : Type*} [DivisionRing R] (φ : E →+* R)
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) {h : ℕ}
    (S : Fin l → Matrix (Fin h) (Fin h) R) : Matrix (Fin a × Fin h) (Fin a × Fin h) R :=
  divisionPencilTensor φ A (optLetter S)

/-- **Lemma 7.38** with (7.39). Let `h ≥ 0` and let `𝖦` be the tuple of `m₀ - 1` generic
`h × h` matrices. If a division ring `E₁` receives `E` by `f` (for instance `E₁ = 𝔅_{K₁}`) and
`U ⊆ E₁^a` is a right subspace with `b₀ = dim U - dim (∑_i A_i U)`, then over `E(𝖦)`,
`rank A(𝖦) ≤ (a - b₀) h`. -/
theorem dimension_loss_rank_at {E₁ : Type*} [DivisionRing E₁] (f : E →+* E₁)
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) (U : Submodule E₁ᵐᵒᵖ (Fin a → E₁))
    (h : ℕ) :
    (rightRank (uniEval foldedFractionConst A (uniGeneric E l h)) : ℤ) ≤
      (a - defect (fun i => (A i).map f) U) * h :=
  dimension_loss_rank f A U h

/-- A shrunk subspace `U ⊆ E₁^a`, `dim (∑_i A_i U) < dim U`, makes `A(𝖦)` singular over `E(𝖦)`
for every `h ≥ 1`. -/
theorem not_isUnit_generic_of_loss {E₁ : Type*} [DivisionRing E₁] (f : E →+* E₁)
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) (U : Submodule E₁ᵐᵒᵖ (Fin a → E₁))
    (hU : finrank E₁ᵐᵒᵖ (imgSum (fun i => (A i).map f) U) < finrank E₁ᵐᵒᵖ U) {h : ℕ}
    (hh : 0 < h) : ¬ IsUnit (uniEval foldedFractionConst A (uniGeneric E l h)) :=
  not_generic_of_loss f A U hU hh

end

end Counting
