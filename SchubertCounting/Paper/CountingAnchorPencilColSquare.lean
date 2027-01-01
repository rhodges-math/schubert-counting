module

public import SchubertCounting.Paper.CountingAnchorPencil

/-!
# The square of Lemma 6.10 with one common column

Begin with the update square of the anchor equations (`Incidence.rowSquare`). Adjoin one more
unknown `D` and one more equation prescribing it, and replace the anchor equation `g_a = 0` of
the `i`th anchor by `g_a - c_i D = 0`. In Lemma 6.10 the block `c_i` is `t_a 𝖱_a`. Eliminating the
update unknowns and `D` leaves the anchor rows of the incidence operator.

All statements hold over an arbitrary ring of blocks.

* `colSquare`: the square, `colSquarePencil`: its affine pencil.
* `isUnit_colSquare_iff`: the square is full exactly when the anchor rows of the incidence
  operator form an invertible square.
* `colPencilRow`, `colPencilColumn`: `ρ_p` selects the final unknown at `p`; `σ` selects the
  equation prescribing `D`.
* `colSquare_inv_sandwich`: `ρ_p A⁻¹ σ = Σ_a C_{p,a} c_a` with `C = 𝐌 (𝐌_𝒜)⁻¹`.
-/

@[expose] public section

namespace Counting.Incidence

open Matrix BruhatIntervals.TypeA

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n))

local notation "M" => Fintype.card (AllowedPos z)
local notation "g" => paramCount a z
local notation "r" => paramCount a' z

/-- Rows and columns of the square of Lemma 6.10: those of the update square, and one more for
the unknown `D` and the equation prescribing it. -/
abbrev ColSquareIndex := RowSquareIndex a a' z ⊕ Unit

/-- The column of `D` in the update square: `-c_i` in the `i`th anchor equation. -/
def anchorInputCol {R : Type*} [Ring R] (c : Fin M → R) :
    Matrix (RowSquareIndex a a' z) Unit R :=
  fun x _ => match x with
    | .inr (.inl i) => -c i
    | _ => 0

/-- **The square of Lemma 6.10.** The update square of the anchor equations, with
`g_{a_i} - c_i D = 0` in place of the `i`th anchor equation and one equation prescribing `D`. -/
noncomputable def colSquare {R : Type*} [Ring R] (obs : Fin M → LowerPos n)
    (x : Fin g → R) (y : Fin r → R) (c : Fin M → R) :
    Matrix (ColSquareIndex a a' z) (ColSquareIndex a a' z) R :=
  fromBlocks (rowSquare a a' z obs x y) (anchorInputCol a a' z c) 0 1

/-- **The affine pencil of Lemma 6.10.** The letters are those of the two charts, with one more
letter in the first list for each anchor equation. -/
noncomputable def colSquarePencil {R : Type*} [Ring R] (obs : Fin M → LowerPos n) :
    Option (Fin (g + M) ⊕ Fin r) → Matrix (ColSquareIndex a a' z) (ColSquareIndex a a' z) R
  | none => fromBlocks (rowSquarePencil a a' z obs none) 0 0 1
  | some (.inl i) => Fin.addCases
      (motive := fun _ => Matrix (ColSquareIndex a a' z) (ColSquareIndex a a' z) R)
      (fun i => fromBlocks (rowSquarePencil a a' z obs (some (.inl i))) 0 0 0)
      (fun i => fromBlocks 0 (anchorInputCol a a' z (Pi.single i 1)) 0 0) i
  | some (.inr j) => fromBlocks (rowSquarePencil a a' z obs (some (.inr j))) 0 0 0

private theorem anchorInputCol_single {R : Type*} [Ring R] (c : Fin M → R)
    (x : RowSquareIndex a a' z) (u : Unit) :
    ∑ i, anchorInputCol a a' z (Pi.single i (1 : R)) x u * c i = anchorInputCol a a' z c x u := by
  rcases x with t | (i | o)
  · simp [anchorInputCol]
  · simp only [anchorInputCol, Pi.single_apply, neg_mul, Finset.sum_neg_distrib, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · exact o.elim0

/-- **The pencil evaluates to the square**, at any assignment of letters in any ring. -/
theorem eval_colSquarePencil_ring {k R : Type*} [Ring k] [Ring R] (φ : k →+* R)
    (obs : Fin M → LowerPos n) (x : Fin g → R) (c : Fin M → R) (y : Fin r → R) :
    evalOverRing φ (colSquarePencil a a' z obs) (Sum.elim (Fin.append x c) y) =
      colSquare a a' z obs x y c := by
  have hold := eval_rowSquarePencil_ring a a' z φ obs x y
  refine Matrix.ext fun i j => ?_
  simp only [evalOverRing, Fintype.sum_sum_type, Fin.sum_univ_add, Sum.elim_inl, Sum.elim_inr,
    Fin.append_left, Fin.append_right, colSquarePencil, Fin.addCases_left, Fin.addCases_right,
    colSquare]
  rcases i with i | i <;> rcases j with j | j
  · have h := congrFun (congrFun hold i) j
    simp only [evalOverRing, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at h
    simp only [fromBlocks_apply₁₁, Matrix.zero_apply, map_zero, zero_mul, Finset.sum_const_zero,
      add_zero]
    exact h
  · simp only [fromBlocks_apply₁₂, Matrix.zero_apply, map_zero, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero]
    rw [← anchorInputCol_single a a' z c i j]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases i with t | (i' | o)
    · simp [anchorInputCol]
    · simp only [anchorInputCol, Pi.single_apply]
      split_ifs <;> simp
    · exact o.elim0
  · simp [fromBlocks_apply₂₁]
  · simp [fromBlocks_apply₂₂]

variable {α β Q : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Ring Q]

/-- A block upper triangular matrix with last diagonal block the identity is invertible exactly
when its first diagonal block is, over any ring. -/
theorem isUnit_fromBlocks_upper_one_iff (S : Matrix α α Q) (B : Matrix α β Q) :
    IsUnit (fromBlocks S B 0 (1 : Matrix β β Q)) ↔ IsUnit S := by
  let T : (Matrix (α ⊕ β) (α ⊕ β) Q)ˣ :=
    ⟨fromBlocks 1 B 0 1, fromBlocks 1 (-B) 0 1, by simp [fromBlocks_multiply],
      by simp [fromBlocks_multiply]⟩
  have hfac : fromBlocks S B 0 (1 : Matrix β β Q) = T.val * fromBlocks S 0 0 1 := by
    simp [T, fromBlocks_multiply]
  have hswap : fromBlocks S 0 0 (1 : Matrix β β Q) =
      (fromBlocks (1 : Matrix β β Q) 0 0 S).submatrix (Equiv.sumComm α β) (Equiv.sumComm α β) :=
    (fromBlocks_submatrix_sum_swap_sum_swap _ _ _ _).symm
  rw [hfac, Units.isUnit_units_mul, hswap, UpdSystem.isUnit_submatrix_equiv_iff]
  exact UpdSystem.isUnit_fromBlocks_lower_iff 0 S isUnit_one

/-- The inverse of a block upper triangular matrix with last diagonal block the identity. -/
theorem inv_fromBlocks_upper_one (S : (Matrix α α Q)ˣ) (B : Matrix α β Q)
    (A : (Matrix (α ⊕ β) (α ⊕ β) Q)ˣ) (hA : A.val = fromBlocks S.val B 0 1) :
    (A⁻¹).val = fromBlocks (S⁻¹).val (-((S⁻¹).val * B)) 0 1 := by
  refine Units.inv_eq_of_mul_eq_one_left ?_
  rw [hA, fromBlocks_multiply, ← fromBlocks_one]
  simp only [S.inv_mul, Matrix.mul_zero, add_zero, Matrix.mul_one, add_neg_cancel,
    Matrix.zero_mul, zero_add]

variable {a a' z}

/-- **Fullness (Lemma 6.10).** The square is full exactly when the anchor rows of the incidence
operator form an invertible square, over any ring of blocks. -/
theorem isUnit_colSquare_iff {R : Type*} [Ring R]
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a') (obs : Fin M → LowerPos n)
    (x : Fin g → R) (y : Fin r → R) (c : Fin M → R) :
    IsUnit (colSquare a a' z obs x y c) ↔
      IsUnit ((operator a a' z (extendParams x) (extendParams y)).submatrix obs
        (allowedNumber z)) := by
  rw [colSquare, isUnit_fromBlocks_upper_one_iff, isUnit_rowSquare_iff hz hz']

variable (a a' z)

/-- **The row `ρ_p`**: the coordinate row of the final unknown at `p` (zero if `p` never holds
an unknown), and zero at `D`. -/
noncomputable def colPencilRow {k : Type*} [Zero k] [One k] (p : LowerPos n) :
    ColSquareIndex a a' z → k :=
  Sum.elim (anchorRow a a' z p) 0

/-- **The column `σ`**: the coordinate column of the equation prescribing `D`. -/
def colPencilColumn {k : Type*} [Zero k] [One k] : ColSquareIndex a a' z → k :=
  Sum.elim 0 1

variable {a a' z}

/-- **The block identity of Lemma 6.10.** When the chosen rows are the anchors of a label and
the anchor matrix `𝐌_𝒜` is invertible with inverse `V⁻¹`, `ρ_p A⁻¹ σ = Σ_a C_{p,a} c_a` for
`C = 𝐌 (𝐌_𝒜)⁻¹`. -/
theorem colSquare_inv_sandwich {k R : Type*} [Ring k] [Ring R] (φ : k →+* R) {d : ℕ}
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a') (L : Label n d)
    (x : Fin g → R) (y : Fin r → R) (c : AllowedPos z → R)
    (A : (Matrix (ColSquareIndex a a' z) (ColSquareIndex a a' z) R)ˣ)
    (hA : A.val = colSquare a a' z (anchorObs z L) x y (c ∘ allowedNumber z))
    (V : (Matrix (AllowedPos z) (AllowedPos z) R)ˣ)
    (hV : V.val = (operator a a' z (extendParams x) (extendParams y)).submatrix
      (anchorRows z L) id) (p : LowerPos n) :
    sandwich φ (colPencilRow a a' z p) (colPencilColumn a a' z) (A⁻¹).val =
      ∑ f, (operator a a' z (extendParams x) (extendParams y) * (V⁻¹).val) p f * c f := by
  classical
  have hSu : IsUnit (rowSquare a a' z (anchorObs z L) x y) :=
    (isUnit_fromBlocks_upper_one_iff _ _).1 (hA ▸ A.isUnit)
  let S := hSu.unit
  have hS : S.val = rowSquare a a' z (anchorObs z L) x y := hSu.unit_spec
  have hinv := inv_fromBlocks_upper_one S (anchorInputCol a a' z (c ∘ allowedNumber z)) A
    (by rw [hA, colSquare, hS])
  have hcol (i : Fin M) :
      sandwich φ (anchorRow a a' z p) (anchorColumn a a' z i) (S⁻¹).val =
        ∑ y', φ (anchorRow a a' z p y') * (S⁻¹).val y' (.inr (.inl i)) := by
    simp only [sandwich, anchorColumn, apply_ite φ, map_one, map_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h61 (i : Fin M) := rowSquare_inv_anchor φ hz hz' L x y S hS V hV p i
  have hB (y' : RowSquareIndex a a' z) :
      (-((S⁻¹).val * anchorInputCol a a' z (c ∘ allowedNumber z))) y' () =
        ∑ i, (S⁻¹).val y' (.inr (.inl i)) * c (allowedNumber z i) := by
    simp [Matrix.neg_apply, Matrix.mul_apply, Fintype.sum_sum_type, anchorInputCol]
  have hsw : sandwich φ (colPencilRow a a' z p) (colPencilColumn a a' z) (A⁻¹).val =
      ∑ y', φ (anchorRow a a' z p y') *
        (-((S⁻¹).val * anchorInputCol a a' z (c ∘ allowedNumber z))) y' () := by
    unfold sandwich
    rw [Fintype.sum_sum_type]
    simp only [colPencilRow, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, map_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Fintype.sum_sum_type]
    simp [colPencilColumn, hinv]
  calc sandwich φ (colPencilRow a a' z p) (colPencilColumn a a' z) (A⁻¹).val
      = ∑ y', φ (anchorRow a a' z p y') *
          ∑ i, (S⁻¹).val y' (.inr (.inl i)) * c (allowedNumber z i) := by
        rw [hsw]
        simp only [hB]
    _ = ∑ i, (∑ y', φ (anchorRow a a' z p y') * (S⁻¹).val y' (.inr (.inl i))) *
          c (allowedNumber z i) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = ∑ i, (operator a a' z (extendParams x) (extendParams y) * (V⁻¹).val) p
          (allowedNumber z i) * c (allowedNumber z i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hcol i, ← h61 i]
    _ = _ := (allowedNumber z).toEquiv.sum_comp
        (fun f => (operator a a' z (extendParams x) (extendParams y) * (V⁻¹).val) p f * c f)

end Counting.Incidence
