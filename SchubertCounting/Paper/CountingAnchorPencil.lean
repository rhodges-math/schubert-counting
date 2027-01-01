module

public import SchubertCounting.Paper.CountingAnchorPencilSquare
public import SchubertCounting.Paper.CountingIncidenceState
public import SchubertCounting.Paper.CountingAdmissible

/-!
# The anchor equations as a linear system (Lemma 6.10)

Begin with one unknown at each free position of `S` and perform the row and column operations
defining `L_F S L_G⁻¹`, introducing one unknown and one equation for each block update.
Finally prescribe the values at the `M` chosen rows. This is the update square
`Incidence.rowSquare a a' z obs`, the evaluation of the affine pencil
`Incidence.rowSquarePencil a a' z obs` (`Incidence.eval_rowSquarePencil_ring`). For a label the
chosen rows are its anchors, `anchorObs`.

* `anchorPencil_size_le`: the pencil has size at most `M + n d`.
* `isUnit_rowSquare_iff`: the square is full exactly when the chosen rows of the incidence
  operator form an invertible square.
* `anchorRow`, `anchorColumn`: `ρ_p` selects the final unknown at `p` (zero if `p` never holds
  an unknown); `σ_a` is the coordinate column of the equation prescribing the value at `a`.
* `rowSquare_inv_sandwich`: **equation (6.11)**, `ρ_p A⁻¹ σ_a = C_{p,a}` with
  `C = 𝐌 (𝐌_𝒜)⁻¹`, over an arbitrary ring of blocks.

The update unknowns are introduced for the column operations first and the row operations
second; the two families of operations commute, so the final values are those of Lemma 6.10.
-/

@[expose] public section

namespace Counting.Incidence

open Matrix BruhatIntervals.TypeA

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n))

local notation "M" => Fintype.card (AllowedPos z)
local notation "Sch" => schedule a a' z

/-- **The size bound of Lemma 6.10**: `M` initial unknowns and at most `n d` block updates. -/
theorem anchorPencil_size_le :
    Fintype.card (RowSquareIndex a a' z) ≤ M + n * numParams a a' z := by
  simp only [Fintype.card_sum, Fintype.card_fin, add_zero]
  have := schedule_length_le a a' z
  omega

/-- The holders of the rows do not depend on the chosen rows. -/
theorem ver_updateSystem (obs obs' : Fin M → LowerPos n) (t : ℕ) (r : Fin (numLower n)) :
    (updateSystem Sch obs).ver t r = (updateSystem Sch obs').ver t r := by
  induction t generalizing r with
  | zero => rfl
  | succ t ih =>
    rw [UpdSystem.ver, UpdSystem.ver, ih]
    rfl

/-- **The row `ρ_p`**: the coordinate row of the final unknown at `p`, and zero if `p` never
holds an unknown. -/
noncomputable def anchorRow {k : Type*} [Zero k] [One k] (p : LowerPos n) :
    RowSquareIndex a a' z → k :=
  open Classical in fun y =>
    if (updateSystem Sch (fun i => (allowedNumber z i).val)).ver (Sch).length
      ((lowerNumber n).symm p) = some y then 1 else 0

/-- **The column `σ_a`**: the coordinate column of the equation prescribing the `i`th chosen
value. -/
def anchorColumn {k : Type*} [Zero k] [One k] (i : Fin M) : RowSquareIndex a a' z → k :=
  open Classical in fun y => if y = .inr (.inl i) then 1 else 0

/-- The anchor rows of a label in the column order of the source positions. -/
noncomputable def anchorObs {d : ℕ} (L : Label n d) : Fin M → LowerPos n :=
  anchorRows z L ∘ allowedNumber z

variable {a a' z}

/-- The final state of the update system is the incidence operator. -/
theorem state_updateSystem_eq_operator {R : Type*} [Ring R]
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a') (obs : Fin M → LowerPos n)
    (x y : ℕ → R) (e : LowerPos n) (j : Fin M) :
    (updateSystem Sch obs).state (fun t => ((Sch).get t).coefficient x y) (Sch).length
      ((lowerNumber n).symm e) j = operator a a' z x y e (allowedNumber z j) := by
  rw [updateSystem_state _ _ _ _ _ _ le_rfl, List.take_of_length_le le_rfl]
  exact apply_schedule_sourceColumn hz hz' _ _ j e

/-- **Fullness (Lemma 6.10).** The update square is full exactly when the chosen rows of the
incidence operator form an invertible square, over any ring of blocks. -/
theorem isUnit_rowSquare_iff {R : Type*} [Ring R]
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a') (obs : Fin M → LowerPos n)
    (x : Fin (paramCount a z) → R) (y : Fin (paramCount a' z) → R) :
    IsUnit (rowSquare a a' z obs x y) ↔
      IsUnit ((operator a a' z (extendParams x) (extendParams y)).submatrix obs
        (allowedNumber z)) := by
  rw [← pivMinor_eq_operator hz hz' obs x y]
  exact (updateSystem Sch obs).isUnit_square_iff _

/-- The scalar sandwich `u A v` of a matrix of blocks between a row and a column of scalars. -/
noncomputable def sandwich {k R ι : Type*} [Semiring k] [Semiring R] [Fintype ι]
    (φ : k →+* R) (u v : ι → k) (A : Matrix ι ι R) : R :=
  ∑ y, ∑ y', φ (u y) * A y y' * φ (v y')

/-- Coordinate rows and columns select entries. -/
theorem sandwich_coord {k R ι : Type*} [Semiring k] [Semiring R] [Fintype ι] [DecidableEq ι]
    (φ : k →+* R) (y₀ : Option ι) (y₁ : ι) (A : Matrix ι ι R) :
    sandwich φ (fun y => if y₀ = some y then 1 else 0) (fun y => if y = y₁ then 1 else 0) A =
      y₀.elim 0 (fun y => A y y₁) := by
  rcases y₀ with _ | y
  · simp [sandwich]
  · simp [sandwich, apply_ite φ, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **Equation (6.11)**, over an arbitrary ring of blocks: `ρ_p A⁻¹ σ_i` is entry `(p, i)` of
the incidence operator times the inverse of its chosen rows. -/
theorem rowSquare_inv_sandwich {k R : Type*} [Ring k] [Ring R] (φ : k →+* R)
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a') (obs : Fin M → LowerPos n)
    (x : Fin (paramCount a z) → R) (y : Fin (paramCount a' z) → R)
    (S : (Matrix (RowSquareIndex a a' z) (RowSquareIndex a a' z) R)ˣ)
    (hS : S.val = rowSquare a a' z obs x y)
    (P : (Matrix (Fin M) (Fin M) R)ˣ)
    (hP : P.val = (operator a a' z (extendParams x) (extendParams y)).submatrix obs
      (allowedNumber z))
    (p : LowerPos n) (i : Fin M) :
    sandwich φ (anchorRow a a' z p) (anchorColumn a a' z i) (S⁻¹).val =
      ∑ j, operator a a' z (extendParams x) (extendParams y) p (allowedNumber z j) *
        (P⁻¹).val j i := by
  classical
  let U := updateSystem Sch obs
  let q := fun t => ((Sch).get t).coefficient (extendParams x) (extendParams y)
  have hP' : P.val = U.pivMinor q := by rw [hP, pivMinor_eq_operator hz hz' obs x y]
  have hrow : anchorRow (k := k) a a' z p = fun y' =>
      if U.ver (Sch).length ((lowerNumber n).symm p) = some y' then 1 else 0 := by
    funext y'
    simp only [anchorRow, U, ver_updateSystem a a' z (fun i => (allowedNumber z i).val) obs]
  have hcol : anchorColumn (k := k) a a' z i = fun y' => if y' = .inr (.inl i) then 1 else 0 := by
    funext y'
    simp only [anchorColumn]
  rw [hrow, hcol, sandwich_coord]
  have h := U.holderRead_inv S hS P hP' ((lowerNumber n).symm p) i
  rw [h, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [state_updateSystem_eq_operator hz hz' obs]

/-- **Equation (6.11) for a label.** When the chosen rows are the anchors of a label, with the
anchor matrix `𝐌_𝒜` invertible with inverse `W`, `ρ_p A⁻¹ σ_a = C_{p,a}` for
`C = 𝐌 (𝐌_𝒜)⁻¹`. -/
theorem rowSquare_inv_anchor {k R : Type*} [Ring k] [Ring R] (φ : k →+* R) {d : ℕ}
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a') (L : Label n d)
    (x : Fin (paramCount a z) → R) (y : Fin (paramCount a' z) → R)
    (S : (Matrix (RowSquareIndex a a' z) (RowSquareIndex a a' z) R)ˣ)
    (hS : S.val = rowSquare a a' z (anchorObs z L) x y)
    (V : (Matrix (AllowedPos z) (AllowedPos z) R)ˣ)
    (hV : V.val = (operator a a' z (extendParams x) (extendParams y)).submatrix
      (anchorRows z L) id)
    (p : LowerPos n) (i : Fin M) :
    sandwich φ (anchorRow a a' z p) (anchorColumn a a' z i) (S⁻¹).val =
      (operator a a' z (extendParams x) (extendParams y) * (V⁻¹).val) p (allowedNumber z i) := by
  let e : Fin M ≃ AllowedPos z := (allowedNumber z).toEquiv
  let P : (Matrix (Fin M) (Fin M) R)ˣ :=
    ⟨V.val.submatrix e e, (V⁻¹).val.submatrix e e,
      by rw [submatrix_mul_equiv, V.mul_inv, submatrix_one_equiv],
      by rw [submatrix_mul_equiv, V.inv_mul, submatrix_one_equiv]⟩
  have hP : P.val = (operator a a' z (extendParams x) (extendParams y)).submatrix
      (anchorObs z L) (allowedNumber z) := by
    change V.val.submatrix e e = _
    rw [hV, submatrix_submatrix]
    rfl
  have hPinv : (P⁻¹).val = (V⁻¹).val.submatrix e e := rfl
  rw [rowSquare_inv_sandwich φ hz hz' _ x y S hS P hP p i, hPinv, Matrix.mul_apply]
  exact e.sum_comp (fun f => operator a a' z (extendParams x) (extendParams y) p f *
    (V⁻¹).val f (e i))

end Counting.Incidence
