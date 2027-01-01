module

public import SchubertCounting.SkewFields.SystemsPivot

/-! # Elimination of a bordered system

For a system `Q y = B x` with output `C y` over a division ring, with `Q` invertible, eliminate
in the bordered matrix `[[Q, -B], [C, 0]]` (the square of the system bordered by the output and the
input). Pivoting first inside `Q` (rows and columns `inl`):

* `SkewFields.PivInv.inl_rows`, `SkewFields.PivInv.inl_cols`: when no nonzero remaining entry of
  the `Q` block is left, every row and every column of `Q` is a pivot row or column (since `Q`
  is invertible);
* `SkewFields.PivInv.schur_out`: the remaining block is then the output `C Q⁻¹ B`.

Further pivots inside the output block (`inr`) are elimination of `C Q⁻¹ B` itself:
`SkewFields.blk_schurStep` and `SkewFields.mem_pivRows_outPiv` identify the steps and the pivots
(`SkewFields.outPiv`) on the block.
-/

@[expose] public section

namespace SkewFields

open Matrix Finset Sum

variable {E : Type*} [DivisionRing E] {m q p : Type*} [Fintype m] [Fintype q] [Fintype p]
  [DecidableEq m] [DecidableEq q] [DecidableEq p]

omit [Fintype q] [Fintype p] [DecidableEq q] in
/-- Sums over pivots with rows `inl`, grouped by the row. -/
theorem sum_fiber_inl {κ : Type*} (S : Finset ((m ⊕ p) × κ)) (hS : ∀ x ∈ S, x.1.isLeft)
    (c : (m ⊕ p) × κ → E) (F : m ⊕ p → E) :
    ∑ x ∈ S, c x * F x.1 = ∑ r, (∑ x ∈ S, if x.1 = inl r then c x else 0) * F (inl r) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨r, hr⟩ := Sum.isLeft_iff.1 (hS x hx)
  simp [hr]

omit [Fintype p] [Fintype q] [DecidableEq p] in
/-- Sums over pivots with columns `inl`, grouped by the column. -/
theorem sum_fiber_inl_right {ρ : Type*} (S : Finset (ρ × (m ⊕ q))) (hS : ∀ x ∈ S, x.2.isLeft)
    (d : ρ × (m ⊕ q) → E) (F : m ⊕ q → E) :
    ∑ y ∈ S, F y.2 * d y = ∑ s, F (inl s) * (∑ y ∈ S, if y.2 = inl s then d y else 0) := by
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨s, hs⟩ := Sum.isLeft_iff.1 (hS y hy)
  simp [hs]

variable {Q Qi : Matrix m m E} {B : Matrix m q E} {C : Matrix p m E}
  {X : Matrix (m ⊕ p) (m ⊕ q) E} {S : Finset ((m ⊕ p) × (m ⊕ q))}

omit [Fintype m] [Fintype q] [Fintype p] [DecidableEq q] in
/-- A row of `Q` that is not a pivot row has no pivot in its fiber. -/
theorem fiber_eq_zero {r : m} (hr : inl r ∉ pivRows S) (c : (m ⊕ p) × (m ⊕ q) → E) :
    (∑ x ∈ S, if x.1 = inl r then c x else 0) = 0 :=
  Finset.sum_eq_zero fun x hx => by
    rw [ite_eq_right_iff]
    intro e
    exact absurd (mem_pivRows.2 ⟨x, hx, e⟩) hr

omit [Fintype m] [Fintype q] [Fintype p] [DecidableEq p] in
/-- A column of `Q` that is not a pivot column has no pivot in its fiber. -/
theorem fiber_eq_zero_right {s : m} (hs : inl s ∉ pivCols S) (d : (m ⊕ p) × (m ⊕ q) → E) :
    (∑ y ∈ S, if y.2 = inl s then d y else 0) = 0 :=
  Finset.sum_eq_zero fun y hy => by
    rw [ite_eq_right_iff]
    intro e
    exact absurd (mem_pivCols.2 ⟨y, hy, e⟩) hs

omit [Fintype q] [Fintype p] in
/-- If no nonzero remaining entry of the block `Q` is left after pivots inside `Q`, every row of
`Q` is a pivot row. -/
theorem PivInv.inl_rows (h : PivInv (fromBlocks Q (-B) C 0) X S)
    (hS : ∀ x ∈ S, x.1.isLeft ∧ x.2.isLeft) (hQ : Q * Qi = 1)
    (hz : ∀ r s, inl r ∉ pivRows S → inl s ∉ pivCols S → X (inl r) (inl s) = 0) (r : m) :
    inl r ∈ pivRows S := by
  by_contra hr
  obtain ⟨c, hc1, hc2⟩ := h.rowComb (inl r) hr
  set c' : m → E := fun r' => ∑ x ∈ S, if x.1 = inl r' then c x else 0
  have key : ∀ s, Q r s = (c' ᵥ* Q) s := by
    intro s
    have e : Q r s = ∑ x ∈ S, c x * fromBlocks Q (-B) C 0 x.1 (inl s) := by
      by_cases hs : inl s ∈ pivCols S
      · obtain ⟨y, hy, hys⟩ := mem_pivCols.1 hs
        have := hc1 y hy
        rwa [hys] at this
      · have := hc2 (inl s) hs
        rw [hz r s hr hs] at this
        exact sub_eq_zero.1 this.symm
    rw [e, sum_fiber_inl S (fun x hx => (hS x hx).1) c (fun i => fromBlocks Q (-B) C 0 i (inl s))]
    rfl
  set w : m → E := Pi.single r 1 - c'
  have hw : w ᵥ* Q = 0 := by
    funext s
    simp only [w, sub_vecMul, Pi.sub_apply, ← key, single_one_vecMul, Pi.zero_apply]
    exact sub_self _
  have := congrFun (congrArg (fun v => v ᵥ* Qi) hw) r
  simp only [vecMul_vecMul, hQ, vecMul_one, zero_vecMul, Pi.zero_apply, w, Pi.sub_apply,
    Pi.single_eq_same, c', fiber_eq_zero hr c, sub_zero] at this
  exact one_ne_zero this

omit [Fintype q] [Fintype p] in
/-- If every row of `Q` is a pivot row (pivots inside `Q`), every column of `Q` is a pivot
column. -/
theorem PivInv.inl_cols (h : PivInv (fromBlocks Q (-B) C 0) X S)
    (hS : ∀ x ∈ S, x.1.isLeft ∧ x.2.isLeft) (hQ : Qi * Q = 1)
    (hrows : ∀ r, inl r ∈ pivRows S) (s : m) : inl s ∈ pivCols S := by
  by_contra hs
  obtain ⟨d, hd⟩ := h.solve fun i => fromBlocks Q (-B) C 0 i (inl s)
  set d' : m → E := fun s' => ∑ y ∈ S, if y.2 = inl s' then d y else 0
  have key : ∀ r, Q r s = (Q *ᵥ d') r := by
    intro r
    obtain ⟨x, hx, hxr⟩ := mem_pivRows.1 (hrows r)
    have e := hd x hx
    rw [hxr, sum_fiber_inl_right S (fun y hy => (hS y hy).2) d] at e
    exact e.symm
  set v : m → E := Pi.single s 1 - d'
  have hv : Q *ᵥ v = 0 := by
    funext r
    simp only [v, mulVec_sub, Pi.sub_apply, ← key, mulVec_single_one, Pi.zero_apply]
    exact sub_self _
  have := congrFun (congrArg (fun u => Qi *ᵥ u) hv) s
  simp only [mulVec_mulVec, hQ, one_mulVec, mulVec_zero, Pi.zero_apply, v, Pi.sub_apply,
    Pi.single_eq_same, d', fiber_eq_zero_right hs d, sub_zero] at this
  exact one_ne_zero this

omit [Fintype q] [Fintype p] in
/-- After all pivots of `Q`, the remaining block is the output `C Q⁻¹ B`. -/
theorem PivInv.schur_out (h : PivInv (fromBlocks Q (-B) C 0) X S)
    (hS : ∀ x ∈ S, x.1.isLeft ∧ x.2.isLeft) (hQ : Q * Qi = 1)
    (hcols : ∀ s, inl s ∈ pivCols S) (i : p) (j : q) :
    X (inr i) (inr j) = (C * Qi * B) i j := by
  have hi : inr i ∉ pivRows S := fun hm => by
    obtain ⟨x, hx, e⟩ := mem_pivRows.1 hm
    have := (hS x hx).1
    rw [e] at this
    exact absurd this (by simp)
  have hj : inr j ∉ pivCols S := fun hm => by
    obtain ⟨x, hx, e⟩ := mem_pivCols.1 hm
    have := (hS x hx).2
    rw [e] at this
    exact absurd this (by simp)
  obtain ⟨c, hc1, hc2⟩ := h.rowComb (inr i) hi
  set c' : m → E := fun r' => ∑ x ∈ S, if x.1 = inl r' then c x else 0
  have hrow : c' ᵥ* Q = fun s => C i s := by
    funext s
    obtain ⟨y, hy, hys⟩ := mem_pivCols.1 (hcols s)
    have := hc1 y hy
    rw [hys, sum_fiber_inl S (fun x hx => (hS x hx).1) c
      (fun i' => fromBlocks Q (-B) C 0 i' (inl s))] at this
    exact this.symm
  have hc' : c' = (fun s => C i s) ᵥ* Qi := by
    rw [← hrow, vecMul_vecMul, hQ, vecMul_one]
  have hc'' : ∀ r, (∑ x ∈ S, if x.1 = inl r then c x else 0) = ((fun s => C i s) ᵥ* Qi) r :=
    fun r => congrFun hc' r
  rw [hc2 (inr j) hj, sum_fiber_inl S (fun x hx => (hS x hx).1) c
    (fun i' => fromBlocks Q (-B) C 0 i' (inr j))]
  simp only [hc'', fromBlocks_apply₂₂, fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.neg_apply,
    mul_neg, Finset.sum_neg_distrib, zero_sub, neg_neg, Matrix.mul_apply, vecMul, dotProduct,
    Finset.sum_mul]

/-! ### The output block -/

/-- The output block of a bordered matrix. -/
def blk (X : Matrix (m ⊕ p) (m ⊕ q) E) : Matrix p q E := fun i j => X (inr i) (inr j)

/-- The pivots inside the output block. -/
def outPiv (S : Finset ((m ⊕ p) × (m ⊕ q))) : Finset (p × q) :=
  Finset.univ.filter fun x => (inr x.1, inr x.2) ∈ S

/-- Every pivot lies in the block of `Q` or in the output block. -/
def SplitPiv (S : Finset ((m ⊕ p) × (m ⊕ q))) : Prop :=
  ∀ x ∈ S, (x.1.isLeft ∧ x.2.isLeft) ∨ (x.1.isRight ∧ x.2.isRight)

omit [Fintype m] in
/-- With pivots split between the two blocks, the pivot rows of the output block are its rows among
the pivot rows. -/
theorem mem_pivRows_outPiv (hS : SplitPiv S) (a : p) :
    a ∈ pivRows (outPiv S) ↔ inr a ∈ pivRows S := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_pivRows.1 h
    exact mem_pivRows.2 ⟨_, (Finset.mem_filter.1 hx).2, rfl⟩
  · intro h
    obtain ⟨y, hy, e⟩ := mem_pivRows.1 h
    rcases hS y hy with h' | h'
    · rw [e] at h'; exact absurd h'.1 (by simp)
    · obtain ⟨b, hb⟩ := Sum.isRight_iff.1 h'.2
      refine mem_pivRows.2 ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [← e, ← hb]
      exact hy

omit [Fintype m] in
/-- With pivots split between the two blocks, the pivot columns of the output block are its columns
among the pivot columns. -/
theorem mem_pivCols_outPiv (hS : SplitPiv S) (b : q) :
    b ∈ pivCols (outPiv S) ↔ inr b ∈ pivCols S := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_pivCols.1 h
    exact mem_pivCols.2 ⟨_, (Finset.mem_filter.1 hx).2, rfl⟩
  · intro h
    obtain ⟨y, hy, e⟩ := mem_pivCols.1 h
    rcases hS y hy with h' | h'
    · rw [e] at h'; exact absurd h'.2 (by simp)
    · obtain ⟨a, ha⟩ := Sum.isRight_iff.1 h'.1
      refine mem_pivCols.2 ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [← e, ← ha]
      exact hy

omit [Fintype m] in
/-- Inserting a pivot of the output block. -/
theorem outPiv_insert (x : p × q) :
    outPiv (insert (inr x.1, inr x.2) S) = insert x (outPiv S) := by
  ext y
  simp [outPiv, Prod.ext_iff]

omit [Fintype m] [Fintype p] [Fintype q] in
/-- Inserting a pivot of the output block keeps the pivots split between the two blocks. -/
theorem splitPiv_insert (hS : SplitPiv S) (x : p × q) :
    SplitPiv (insert ((inr x.1, inr x.2) : (m ⊕ p) × (m ⊕ q)) S) := by
  intro y hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · right; simp
  · exact hS y hy

omit [Fintype m] in
/-- A step at a pivot of the output block is a step of elimination on the block. -/
theorem blk_schurStep (hS : SplitPiv S) (x : p × q) :
    blk (schurStep X S (inr x.1, inr x.2)) = schurStep (blk X) (outPiv S) x := by
  have hS' := splitPiv_insert hS x
  funext i j
  simp only [blk, schurStep, ← outPiv_insert, mem_pivRows_outPiv hS', mem_pivCols_outPiv hS']

end SkewFields
