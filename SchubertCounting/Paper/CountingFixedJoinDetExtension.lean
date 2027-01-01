module

public import SchubertCounting.Paper.CountingFixedJoinDetAlgorithm
public import SchubertCounting.Paper.CountingCoeffPathBorder
public import SchubertCounting.Paper.CountingRankRoundMain

/-! # Extending a full square of tensor blocks -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {s j : ℕ}

/-- Restrict a tensor matrix to the rows and columns of an ordered square prefix. -/
def OrderPrefix.blocks {J R : Type*} (pre : OrderPrefix s j)
    (A : Matrix (Fin s × J) (Fin s × J) R) : Matrix (Fin j × J) (Fin j × J) R :=
  A.submatrix (Prod.map pre.row id) (Prod.map pre.col id)

/-- Appending unused indices keeps both prefix enumerations injective. -/
theorem OrderPrefix.extend_injective (pre : OrderPrefix s j) {p : Fin s × Fin s}
    (hr : Function.Injective pre.row) (hc : Function.Injective pre.col)
    (hp : ∀ i, pre.row i ≠ p.1 ∧ pre.col i ≠ p.2) :
    Function.Injective (pre.extend p).row ∧ Function.Injective (pre.extend p).col :=
  ⟨Fin.snoc_injective_of_injective hr (fun ⟨i, hi⟩ => (hp i).1 hi),
   Fin.snoc_injective_of_injective hc (fun ⟨i, hi⟩ => (hp i).2 hi)⟩

private theorem submatrix_mul_middle {R m n p a b : Type*} [Semiring R] [Fintype n]
    (L : Matrix m n R) (M : Matrix n p R) (r : a → m) (c : b → p) :
    (L * M).submatrix r c = L.submatrix r id * M.submatrix id c := rfl

/-- A full matrix with a shorter full block prefix has an unused row and column whose
bordered square has rank strictly greater than that of the prefix. -/
theorem OrderPrefix.exists_extend_rank_gt {J D : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    [DivisionRing D] (pre : OrderPrefix s j) (A : Matrix (Fin s × J) (Fin s × J) D)
    (hj : j < s) (hA : IsUnit A) (hP : IsUnit (pre.blocks A)) :
    ∃ p : Fin s × Fin s, (∀ i, pre.row i ≠ p.1 ∧ pre.col i ≠ p.2) ∧
      j * Fintype.card J < rightRank ((pre.extend p).blocks A) := by
  classical
  let rs := Prod.map pre.row (id : J → J)
  let cs := Prod.map pre.col (id : J → J)
  let P := pre.blocks A
  let V := A.submatrix id cs
  let U := A.submatrix rs id
  obtain ⟨u, hu⟩ := hP
  let Pi : Matrix (Fin j × J) (Fin j × J) D := ↑u⁻¹
  have hPi : P * Pi = 1 := by rw [show P = ↑u from hu.symm]; exact u.mul_inv
  have hPi' : Pi * P = 1 := by rw [show P = ↑u from hu.symm]; exact u.inv_mul
  have hne : A ≠ V * Pi * U := by
    intro h
    have hlo := card_le_rightRank_of_ker _ ((isUnit_iff_mulVec_eq_zero _).mp hA)
    have hhi := (rightRank_mul_le (V * Pi) U).trans (rightRank_le_card (V * Pi))
    rw [← h] at hhi
    simp only [Fintype.card_prod, Fintype.card_fin] at hlo hhi
    exact (Nat.mul_lt_mul_of_pos_right hj Fintype.card_pos).not_ge (hlo.trans hhi)
  obtain ⟨x, y, hxy⟩ : ∃ x y, A x y ≠ (V * Pi * U) x y := by
    by_contra! h
    exact hne (Matrix.ext h)
  have hrow : (V * Pi * U).submatrix rs id = U := by
    simp only [submatrix_mul_middle, Matrix.submatrix_id_id]
    change P * Pi * U = U
    rw [hPi, Matrix.one_mul]
  have hcol : (V * Pi * U).submatrix id cs = V := by
    rw [Matrix.mul_assoc]
    simp only [submatrix_mul_middle, Matrix.submatrix_id_id]
    change V * (Pi * P) = V
    rw [hPi', Matrix.mul_one]
  let p : Fin s × Fin s := (x.1, y.1)
  refine ⟨p, fun i => ⟨?_, ?_⟩, ?_⟩
  · intro hi
    apply hxy
    have he := congrArg (fun M : Matrix (Fin j × J) (Fin s × J) D => M (i, x.2) y) hrow
    change (V * Pi * U) (pre.row i, x.2) y = A (pre.row i, x.2) y at he
    rw [show pre.row i = x.1 from hi] at he
    exact he.symm
  · intro hi
    apply hxy
    have he := congrArg (fun M : Matrix (Fin s × J) (Fin j × J) D => M x (i, y.2)) hcol
    change (V * Pi * U) x (pre.col i, y.2) = A x (pre.col i, y.2) at he
    rw [show pre.col i = y.1 from hi] at he
    exact he.symm
  let r (v : J) := (p.1, v)
  let c (v : J) := (p.2, v)
  let W := A.submatrix r c
  let V' := V.submatrix r id
  let U' := U.submatrix id c
  let e : ((Fin j × J) ⊕ J) → Fin (j + 1) × J :=
    Sum.elim (fun t => (t.1.castSucc, t.2)) (fun t => (Fin.last j, t))
  have he : ((pre.extend p).blocks A).submatrix e e = fromBlocks P U' V' W := by
    apply Matrix.ext
    rintro (⟨i, v⟩ | v) (⟨l, w⟩ | w) <;>
      simp [OrderPrefix.blocks, OrderPrefix.extend, e, P, U', U, V', V, W, r, c, rs, cs]
  have hW : W ≠ V' * Pi * U' := by
    intro hw
    apply hxy
    have h := congrArg (fun M : Matrix J J D => M x.2 y.2) hw
    have hs : (V * Pi * U).submatrix r c = V' * Pi * U' := by
      simp only [submatrix_mul_middle, Matrix.submatrix_id_id]
      rfl
    rw [← hs] at h
    exact h
  have hlt : Fintype.card (Fin j × J) < rightRank (fromBlocks P U' V' W) :=
    lt_of_not_ge (fun h => hW ((rightRank_border_le_iff hPi U' V' W).mp h))
  rw [← he, Fintype.card_prod, Fintype.card_fin] at hlt
  exact hlt.trans_le (rightRank_submatrix_le _ e e)

variable {E : Type} [Field E] [DecidableEq E]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {hX hY : ℕ}

/-- The finite prefix search succeeds when a singular candidate obeys the tensor rank gap. -/
theorem selectFullPrefix_exists_of_rankGap {J D : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    [DivisionRing D] (pre : OrderPrefix s j) (A : Matrix (Fin s × J) (Fin s × J) D)
    (hj : j < s) (hA : IsUnit A) (hP : IsUnit (pre.blocks A))
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY)
    (hGap : ∀ p, (∀ i, pre.row i ≠ p.1 ∧ pre.col i ≠ p.2) →
      productBaseFull ((pre.extend p).coefficients C) TX TY eX eY = false →
      rightRank ((pre.extend p).blocks A) ≤ j * Fintype.card J) :
    ∃ p, selectFullPrefix pre C TX TY eX eY = some p := by
  obtain ⟨p, hp, hr⟩ := pre.exists_extend_rank_gt A hj hA hP
  apply selectFullPrefix_exists pre C TX TY eX eY
  refine ⟨p, ?_⟩
  have ht : productBaseFull ((pre.extend p).coefficients C) TX TY eX eY = true := by
    cases h : productBaseFull ((pre.extend p).coefficients C) TX TY eX eY
    · exact (hr.not_ge (hGap p hp h)).elim
    · rfl
  simp [fullPrefixExtension, hp, ht]

end Counting.FixedJoin
