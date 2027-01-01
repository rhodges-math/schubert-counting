module

public import SchubertCounting.Paper.CountingProbePairSolves
public import SchubertCounting.Paper.CountingProbePairBlocksOrders

/-! # Lemma 8.31 for a direct sum of two pencils (proof of Proposition 8.35)

In the proof of Proposition 8.35 for the exponents of `𝖷`, Lemma 8.31 is applied to the direct
sum `N` of two pencils `N₁`, `N₂` over `K(π)` in the letters of `𝖸`, with
`N(𝖸) = N₁(𝖸) ⊕ N₂(𝖸)`, and to constant matrices `P`, `Q`, `η` of block form: for (i)
`P = (P₁ P₂)`, `Q = (Q₁; 0)`, `η_c = (0; η₂)`, and for (ii) `P = (P₁ 0)`, `Q = (Q₁; Q₂)`,
`η_r = (0 η₂)`. Only one diagonal block of `N(·)⁻¹` contributes to each product, so the
hypotheses and conclusions of Lemma 8.31 are those for the blocks.

* `dsumPencil N₁ N₂`: the direct sum, on the coordinates `Fin (d₁ + d₂)`.
* `inverse_fromBlocks_diag`: the inverse of an invertible block diagonal matrix.
* `two_solves_dsum_column`, `two_solves_dsum_row`: Lemma 8.31 (i), (ii) for the direct sum.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin Preserve BitStep CentralMultivar

noncomputable section

section Blocks

variable {R : Type*} [Ring R] {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
  [DecidableEq β]

/-- **The inverse of a block diagonal matrix** with invertible diagonal blocks is block diagonal
with the inverse blocks. -/
theorem inverse_fromBlocks_diag {X₁ : Matrix α α R} {X₂ : Matrix β β R} (h₁ : IsUnit X₁)
    (h₂ : IsUnit X₂) :
    IsUnit (fromBlocks X₁ 0 0 X₂) ∧
      Ring.inverse (fromBlocks X₁ 0 0 X₂) = fromBlocks (Ring.inverse X₁) 0 0 (Ring.inverse X₂) := by
  have hl : fromBlocks X₁ 0 0 X₂ * fromBlocks (Ring.inverse X₁) 0 0 (Ring.inverse X₂) = 1 := by
    rw [fromBlocks_multiply, Ring.mul_inverse_cancel _ h₁, Ring.mul_inverse_cancel _ h₂]
    simp
  have hr : fromBlocks (Ring.inverse X₁) 0 0 (Ring.inverse X₂) * fromBlocks X₁ 0 0 X₂ = 1 := by
    rw [fromBlocks_multiply, Ring.inverse_mul_cancel _ h₁, Ring.inverse_mul_cancel _ h₂]
    simp
  exact ⟨⟨⟨_, _, hl, hr⟩, rfl⟩, Ring.inverse_unit (⟨_, _, hl, hr⟩ : (Matrix _ _ R)ˣ)⟩

/-- The diagonal blocks of an invertible block diagonal matrix are invertible. -/
theorem isUnit_of_fromBlocks_diag {X₁ : Matrix α α R} {X₂ : Matrix β β R}
    (hX : IsUnit (fromBlocks X₁ 0 0 X₂)) : IsUnit X₁ ∧ IsUnit X₂ := by
  obtain ⟨u, hu⟩ := hX
  have hl := u.mul_inv
  have hr := u.inv_mul
  rw [hu, ← fromBlocks_toBlocks (↑u⁻¹ : Matrix (α ⊕ β) (α ⊕ β) R), fromBlocks_multiply,
    ← fromBlocks_one, fromBlocks_inj] at hl hr
  simp only [Matrix.zero_mul, add_zero, zero_add, Matrix.mul_zero] at hl hr
  exact ⟨⟨⟨X₁, _, hl.1, hr.1⟩, rfl⟩, ⟨⟨X₂, _, hl.2.2.2, hr.2.2.2⟩, rfl⟩⟩

end Blocks

variable {K : Type} [Field K] {E Ω : Type} [DivisionRing E] [Algebra K E] [DivisionRing Ω]
  {m h d₁ d₂ : ℕ}

/-- **The direct sum of two pencils**, on the coordinates `Fin (d₁ + d₂)`. -/
def dsumPencil {R : Type*} [Zero R] (N₁ : Option (Fin m) → Matrix (Fin d₁) (Fin d₁) R)
    (N₂ : Option (Fin m) → Matrix (Fin d₂) (Fin d₂) R) :
    Option (Fin m) → Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) R :=
  fun l => (fromBlocks (N₁ l) 0 0 (N₂ l)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The evaluation of the direct sum at letters in `E` is the direct sum of the evaluations. -/
theorem evalLetters_dsum (Y : Fin m → E) (N₁ : Option (Fin m) → Matrix (Fin d₁) (Fin d₁) (Laur K))
    (N₂ : Option (Fin m) → Matrix (Fin d₂) (Fin d₂) (Laur K)) :
    evalLetters Y (dsumPencil N₁ N₂) = (fromBlocks (evalLetters Y N₁) 0 0
      (evalLetters Y N₂)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  refine Matrix.ext fun z z' => ?_
  simp only [evalLetters, dsumPencil, submatrix_apply]
  rcases finSumFinEquiv.symm z with a | a <;> rcases finSumFinEquiv.symm z' with b | b <;>
    simp [fromBlocks, evalLetters]

/-- The coordinates of the evaluation of the direct sum at a tuple. -/
def dsumIndex (d₁ d₂ q : ℕ) : Fin (d₁ + d₂) × Fin q ≃ (Fin d₁ × Fin q) ⊕ (Fin d₂ × Fin q) :=
  (finSumFinEquiv.symm.prodCongr (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _)

/-- The evaluation of the direct sum at a tuple is the direct sum of the evaluations. -/
theorem tensMat_dsum {q : ℕ} (N₁ : Option (Fin m) → Matrix (Fin d₁) (Fin d₁) (Laur K))
    (N₂ : Option (Fin m) → Matrix (Fin d₂) (Fin d₂) (Laur K))
    (S : Option (Fin m) → Matrix (Fin q) (Fin q) K) :
    tensMat (dsumPencil N₁ N₂) S = (fromBlocks (tensMat N₁ S) 0 0 (tensMat N₂ S)).submatrix
      (dsumIndex d₁ d₂ q) (dsumIndex d₁ d₂ q) := by
  refine Matrix.ext fun z z' => ?_
  simp only [tensMat, dsumPencil, submatrix_apply, dsumIndex, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  rcases finSumFinEquiv.symm z.1 with a | a <;> rcases finSumFinEquiv.symm z'.1 with b | b <;>
    simp [fromBlocks, tensMat]

variable {q t n : ℕ}

private theorem rankKronR_zero {a b : ℕ} :
    (rankKronR (h := q) (0 : Matrix (Fin a) (Fin b) (Laur K))) = 0 := by
  refine Matrix.ext fun x y => ?_
  simp [rankKronR]

private theorem rankKronR_fromCols (P₁ : Matrix (Fin t) (Fin d₁) (Laur K))
    (P₂ : Matrix (Fin t) (Fin d₂) (Laur K)) :
    (rankKronR (h := q) ((fromCols P₁ P₂).submatrix id finSumFinEquiv.symm) :
      Matrix (Fin t × Fin q) (Fin (d₁ + d₂) × Fin q) (Laur K)) =
      (fromCols (rankKronR P₁) (rankKronR P₂)).submatrix id (dsumIndex d₁ d₂ q) := by
  refine Matrix.ext fun x z => ?_
  simp only [rankKronR, submatrix_apply, dsumIndex, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_apply, id]
  rcases finSumFinEquiv.symm z.1 with a | a <;> simp [rankKronR]

private theorem rankKronR_fromRows (Q₁ : Matrix (Fin d₁) (Fin n) (Laur K))
    (Q₂ : Matrix (Fin d₂) (Fin n) (Laur K)) :
    (rankKronR (h := q) ((fromRows Q₁ Q₂).submatrix finSumFinEquiv.symm id) :
      Matrix (Fin (d₁ + d₂) × Fin q) (Fin n × Fin q) (Laur K)) =
      (fromRows (rankKronR Q₁) (rankKronR Q₂)).submatrix (dsumIndex d₁ d₂ q) id := by
  refine Matrix.ext fun z x => ?_
  simp only [rankKronR, submatrix_apply, dsumIndex, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_apply, id]
  rcases finSumFinEquiv.symm z.1 with a | a <;> simp [rankKronR]

private theorem repeatCol_sum (η₂ : Fin d₂ → Laur K) :
    (repeatCol (α := Fin q) (fun z => Sum.elim (0 : Fin d₁ → Laur K) η₂ (finSumFinEquiv.symm z)) :
      Matrix (Fin (d₁ + d₂) × Fin q) (Fin q) (Laur K)) =
      (fromRows (0 : Matrix (Fin d₁ × Fin q) (Fin q) (Laur K)) (repeatCol η₂)).submatrix
        (dsumIndex d₁ d₂ q) id := by
  refine Matrix.ext fun z x => ?_
  simp only [repeatCol, submatrix_apply, dsumIndex, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_apply, id, Matrix.of_apply]
  rcases finSumFinEquiv.symm z.1 with a | a <;> simp

private theorem repeatRow_sum (η₂ : Fin d₂ → Laur K) :
    (repeatRow (α := Fin q) (fun z => Sum.elim (0 : Fin d₁ → Laur K) η₂ (finSumFinEquiv.symm z)) :
      Matrix (Fin q) (Fin (d₁ + d₂) × Fin q) (Laur K)) =
      (fromCols (0 : Matrix (Fin q) (Fin d₁ × Fin q) (Laur K)) (repeatRow η₂)).submatrix id
        (dsumIndex d₁ d₂ q) := by
  refine Matrix.ext fun x z => ?_
  simp only [repeatRow, submatrix_apply, dsumIndex, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_apply, id, Matrix.of_apply]
  rcases finSumFinEquiv.symm z.1 with a | a <;> simp

variable {nT s : ℕ} {T : Fin m → Matrix (Fin nT) (Fin nT) K}

local notation "φ" => mapL (algebraMap K E)

private theorem map_fromCols_sub {a b : ℕ} (P₁ : Matrix (Fin t) (Fin a) (Laur K))
    (P₂ : Matrix (Fin t) (Fin b) (Laur K)) :
    ((fromCols P₁ P₂).submatrix id finSumFinEquiv.symm).map φ =
      (fromCols (P₁.map φ) (P₂.map φ)).submatrix id finSumFinEquiv.symm := by
  rw [← submatrix_map, fromCols_map]

private theorem map_fromRows_sub {a b : ℕ} (Q₁ : Matrix (Fin a) (Fin n) (Laur K))
    (Q₂ : Matrix (Fin b) (Fin n) (Laur K)) :
    ((fromRows Q₁ Q₂).submatrix finSumFinEquiv.symm id).map φ =
      (fromRows (Q₁.map φ) (Q₂.map φ)).submatrix finSumFinEquiv.symm id := by
  rw [← submatrix_map, fromRows_map]

private theorem map_sumElim (η₂ : Fin d₂ → Laur K) :
    (fun i => φ (Sum.elim (0 : Fin d₁ → Laur K) η₂ (finSumFinEquiv.symm i))) =
      Sum.elim (0 : Fin d₁ → Laur E) (fun i => φ (η₂ i)) ∘ finSumFinEquiv.symm := by
  funext i
  simp only [Function.comp]
  rcases finSumFinEquiv.symm i with a | a <;> simp

/-- **Lemma 8.31 (i) for a direct sum.** Let `T` satisfy the conclusion of Proposition 7.48 for
pencils of size at most `s` over `K(π)` at the generic size `h`, let `S` be its probe tuple, and
let `N₁`, `N₂` be pencils over `K(π)` with `N₁(𝖸)`, `N₂(𝖸)` invertible over `E(π)` and
`d₁ + d₂ + t ≤ s`. If `P₁ N₁(𝖸)⁻¹ Q₁ x = P₂ N₂(𝖸)⁻¹ η₂` has an integral solution over `E(π)`,
then `N₁(S)`, `N₂(S)` are invertible and
`(P₁ ⊗ Id) N₁(S)⁻¹ (Q₁ ⊗ Id) x = (P₂ ⊗ Id) N₂(S)⁻¹ (η₂ ⊗ Id)` has an integral solution over
`K(π)`. (Lemma 8.31 (i) with `N = N₁ ⊕ N₂`, `P = (P₁ P₂)`, `Q = (Q₁; 0)`, `η_c = (0; η₂)`.) -/
theorem two_solves_dsum_column (hP : OutputPreservation K T s h) (e : Fin nT)
    (G : LetterSplit K E Ω m h) (N₁ : Option (Fin m) → Matrix (Fin d₁) (Fin d₁) (Laur K))
    (N₂ : Option (Fin m) → Matrix (Fin d₂) (Fin d₂) (Laur K))
    (hN₁ : IsUnit (evalLetters G.letter N₁)) (hN₂ : IsUnit (evalLetters G.letter N₂))
    (hdt : d₁ + d₂ + t ≤ s) (P₁ : Matrix (Fin t) (Fin d₁) (Laur K))
    (P₂ : Matrix (Fin t) (Fin d₂) (Laur K)) (Q₁ : Matrix (Fin d₁) (Fin n) (Laur K))
    (η₂ : Fin d₂ → Laur K)
    (hx : ∃ x : Fin n → Laur E, (∀ j, IsIntL (x j)) ∧
      (P₁.map φ * Ring.inverse (evalLetters G.letter N₁) * Q₁.map φ) *ᵥ x =
      (P₂.map φ * Ring.inverse (evalLetters G.letter N₂)) *ᵥ fun i => φ (η₂ i)) :
    IsUnit (tensMat N₁ (optLetter (probeTuple T e))) ∧
    IsUnit (tensMat N₂ (optLetter (probeTuple T e))) ∧
    ∃ x : Matrix (Fin n × Fin ((m + 2) * nT)) (Fin ((m + 2) * nT)) (Laur K), IsIntMat x ∧
      rankKronR P₁ * Ring.inverse (tensMat N₁ (optLetter (probeTuple T e))) * rankKronR Q₁ * x =
        rankKronR P₂ * Ring.inverse (tensMat N₂ (optLetter (probeTuple T e))) * repeatCol η₂ := by
  set S := optLetter (probeTuple T e)
  set P := (fromCols P₁ P₂).submatrix id finSumFinEquiv.symm
  set Q := (fromRows Q₁ (0 : Matrix (Fin d₂) (Fin n) (Laur K))).submatrix finSumFinEquiv.symm id
  set η : Fin (d₁ + d₂) → Laur K := fun z => Sum.elim 0 η₂ (finSumFinEquiv.symm z)
  obtain ⟨hU, hinv⟩ := inverse_fromBlocks_diag hN₁ hN₂
  have hNY : IsUnit (evalLetters G.letter (dsumPencil N₁ N₂)) := by
    rw [evalLetters_dsum, isUnit_submatrix_iff]
    exact hU
  have hinvY : Ring.inverse (evalLetters G.letter (dsumPencil N₁ N₂)) =
      (fromBlocks (Ring.inverse (evalLetters G.letter N₁)) 0 0
        (Ring.inverse (evalLetters G.letter N₂))).submatrix finSumFinEquiv.symm
          finSumFinEquiv.symm := by
    rw [evalLetters_dsum, inverse_submatrix_equiv, hinv]
  obtain ⟨hNS, x, hxI, hxe⟩ := two_solves_column hP e G (dsumPencil N₁ N₂) hNY
    (by omega) P Q η (by
      obtain ⟨x, hxI, hxe⟩ := hx
      refine ⟨x, hxI, ?_⟩
      rw [map_fromCols_sub, map_fromRows_sub, map_sumElim, hinvY, submatrix_mul_equiv,
        submatrix_mul_equiv, fromCols_mul_fromBlocks, fromCols_mul_fromRows,
        submatrix_mulVec_equiv]
      simp only [Equiv.symm_symm, Function.comp_assoc, Function.comp_id, submatrix_id_id]
      simpa using hxe)
  rw [tensMat_dsum, isUnit_submatrix_iff] at hNS
  obtain ⟨hS₁, hS₂⟩ := isUnit_of_fromBlocks_diag hNS
  obtain ⟨-, hinvS⟩ := inverse_fromBlocks_diag hS₁ hS₂
  refine ⟨hS₁, hS₂, x, hxI, ?_⟩
  rw [tensMat_dsum, inverse_submatrix_equiv, hinvS, rankKronR_fromCols, rankKronR_fromRows,
    repeatCol_sum, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows, fromCols_mul_fromRows] at hxe
  simpa [rankKronR_zero] using hxe

/-- **Lemma 8.31 (ii) for a direct sum.** As `two_solves_dsum_column`, for the row equation:
if `y P₁ N₁(𝖸)⁻¹ Q₁ = η₂ N₂(𝖸)⁻¹ Q₂` has an integral solution over `E(π)`, then
`y (P₁ ⊗ Id) N₁(S)⁻¹ (Q₁ ⊗ Id) = (η₂ ⊗ Id) N₂(S)⁻¹ (Q₂ ⊗ Id)` has an integral solution over
`K(π)`. (Lemma 8.31 (ii) with `N = N₁ ⊕ N₂`, `P = (P₁ 0)`, `Q = (Q₁; Q₂)`,
`η_r = (0 η₂)`.) -/
theorem two_solves_dsum_row (hP : OutputPreservation K T s h) (e : Fin nT)
    (G : LetterSplit K E Ω m h) (N₁ : Option (Fin m) → Matrix (Fin d₁) (Fin d₁) (Laur K))
    (N₂ : Option (Fin m) → Matrix (Fin d₂) (Fin d₂) (Laur K))
    (hN₁ : IsUnit (evalLetters G.letter N₁)) (hN₂ : IsUnit (evalLetters G.letter N₂))
    (hdt : d₁ + d₂ + t ≤ s) (P₁ : Matrix (Fin n) (Fin d₁) (Laur K))
    (Q₁ : Matrix (Fin d₁) (Fin t) (Laur K)) (Q₂ : Matrix (Fin d₂) (Fin t) (Laur K))
    (η₂ : Fin d₂ → Laur K)
    (hy : ∃ y : Fin n → Laur E, (∀ i, IsIntL (y i)) ∧
      y ᵥ* (P₁.map φ * Ring.inverse (evalLetters G.letter N₁) * Q₁.map φ) =
      ((fun i => φ (η₂ i)) ᵥ* Ring.inverse (evalLetters G.letter N₂)) ᵥ* Q₂.map φ) :
    IsUnit (tensMat N₁ (optLetter (probeTuple T e))) ∧
    IsUnit (tensMat N₂ (optLetter (probeTuple T e))) ∧
    ∃ y : Matrix (Fin ((m + 2) * nT)) (Fin n × Fin ((m + 2) * nT)) (Laur K), IsIntMat y ∧
      y * (rankKronR P₁ * Ring.inverse (tensMat N₁ (optLetter (probeTuple T e))) *
        rankKronR Q₁) =
        repeatRow η₂ * Ring.inverse (tensMat N₂ (optLetter (probeTuple T e))) * rankKronR Q₂ := by
  set S := optLetter (probeTuple T e)
  set P := (fromCols P₁ (0 : Matrix (Fin n) (Fin d₂) (Laur K))).submatrix id finSumFinEquiv.symm
  set Q := (fromRows Q₁ Q₂).submatrix finSumFinEquiv.symm id
  set η : Fin (d₁ + d₂) → Laur K := fun z => Sum.elim 0 η₂ (finSumFinEquiv.symm z)
  obtain ⟨hU, hinv⟩ := inverse_fromBlocks_diag hN₁ hN₂
  have hNY : IsUnit (evalLetters G.letter (dsumPencil N₁ N₂)) := by
    rw [evalLetters_dsum, isUnit_submatrix_iff]
    exact hU
  have hinvY : Ring.inverse (evalLetters G.letter (dsumPencil N₁ N₂)) =
      (fromBlocks (Ring.inverse (evalLetters G.letter N₁)) 0 0
        (Ring.inverse (evalLetters G.letter N₂))).submatrix finSumFinEquiv.symm
          finSumFinEquiv.symm := by
    rw [evalLetters_dsum, inverse_submatrix_equiv, hinv]
  obtain ⟨hNS, y, hyI, hye⟩ := two_solves_row hP e G (dsumPencil N₁ N₂) hNY
    (by omega) P Q η (by
      obtain ⟨y, hyI, hye⟩ := hy
      refine ⟨y, hyI, ?_⟩
      rw [map_fromCols_sub, map_fromRows_sub, map_sumElim, hinvY, submatrix_mul_equiv,
        submatrix_mul_equiv, fromCols_mul_fromBlocks, fromCols_mul_fromRows,
        submatrix_id_id]
      simp only [submatrix_vecMul_equiv, Equiv.symm_symm, Function.comp_assoc,
        Equiv.symm_comp_self, Function.comp_id, vecMul_fromBlocks, sumElim_vecMul_fromRows]
      simpa [Matrix.vecMul_vecMul] using hye)
  rw [tensMat_dsum, isUnit_submatrix_iff] at hNS
  obtain ⟨hS₁, hS₂⟩ := isUnit_of_fromBlocks_diag hNS
  obtain ⟨-, hinvS⟩ := inverse_fromBlocks_diag hS₁ hS₂
  refine ⟨hS₁, hS₂, y, hyI, ?_⟩
  rw [tensMat_dsum, inverse_submatrix_equiv, hinvS, rankKronR_fromCols, rankKronR_fromRows,
    repeatRow_sum] at hye
  simp only [Matrix.mul_assoc, submatrix_mul_equiv, fromBlocks_mul_fromRows,
    fromCols_mul_fromRows, submatrix_id_id] at hye
  simpa [Matrix.mul_assoc, rankKronR_zero] using hye

end

end Counting.ProbePair
