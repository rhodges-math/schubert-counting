module

public import SchubertCounting.SkewFields.Systems
public import Mathlib.Tactic.NoncommRing

/-! # Pivots in Gaussian elimination over a division ring

Let `A : Matrix ρ κ E` over a division ring. A set `S ⊆ ρ × κ` of pivots pairs the pivot rows
`I = pivRows S` with the pivot columns `J = pivCols S`; the square `A_{I,J}` in pivot order is
`pivSq A S`. One elimination step at a pivot `p` (`SkewFields.schurStep`) replaces each entry
outside the rows and columns of `insert p S` by `X i j - X i p₂ (X p₁ p₂)⁻¹ X p₁ j`.

The invariant `SkewFields.PivInv A X S` describes the current matrix `X` after the pivots `S`:
the pairing is a matching, `A_{I,J}` has zero right kernel, and every row `i ∉ I` has
coefficients `c` with `A_{i,J} = c A_{I,J}` and `X i j = A i j - c A_{I,j}` for `j ∉ J`. This is the
Schur complement formula `X i j = A i j - A_{i,J} (A_{I,J})⁻¹ A_{I,j}`, eliminating the unknowns of
`J` with the equations of `I` all at once.

* `SkewFields.pivInv_empty`, `SkewFields.PivInv.step`: the invariant holds initially and is
  preserved by a step at a nonzero pivot.
* `SkewFields.PivInv.isUnit_pivSq`, `SkewFields.PivInv.left_ker`, `SkewFields.PivInv.solve`:
  `A_{I,J}` is invertible.
* `SkewFields.PivInv.row_comb`, `SkewFields.PivInv.col_comb`: when the remaining row (column)
  vanishes, the row (column) of `A` is a combination of the pivot rows (columns).
-/

@[expose] public section

namespace SkewFields

open Matrix Finset

variable {E : Type*} [DivisionRing E] {ρ κ : Type*} [DecidableEq ρ] [DecidableEq κ]

/-- The pivot rows `I`. -/
def pivRows (S : Finset (ρ × κ)) : Finset ρ := S.image Prod.fst

/-- The pivot columns `J`. -/
def pivCols (S : Finset (ρ × κ)) : Finset κ := S.image Prod.snd

/-- The square `A_{I,J}` in pivot order: the entry at `(x, y)` is `A x₁ y₂`. -/
def pivSq (A : Matrix ρ κ E) (S : Finset (ρ × κ)) : Matrix S S E := fun x y => A x.1.1 y.1.2

/-- One elimination step at the pivot `p`: the Schur complement on the positions outside the
rows and columns of `insert p S`. -/
def schurStep (X : Matrix ρ κ E) (S : Finset (ρ × κ)) (p : ρ × κ) : Matrix ρ κ E :=
  fun i j => if i ∉ pivRows (insert p S) ∧ j ∉ pivCols (insert p S) then
    X i j - X i p.2 * (X p.1 p.2)⁻¹ * X p.1 j else X i j

omit [DecidableEq κ] in
/-- The pivot rows are the rows of the pivots. -/
theorem mem_pivRows {S : Finset (ρ × κ)} {i : ρ} : i ∈ pivRows S ↔ ∃ x ∈ S, x.1 = i := by
  simp [pivRows]

omit [DecidableEq ρ] in
/-- The pivot columns are the columns of the pivots. -/
theorem mem_pivCols {S : Finset (ρ × κ)} {j : κ} : j ∈ pivCols S ↔ ∃ x ∈ S, x.2 = j := by
  simp [pivCols]

/-- The invariant of elimination after the pivots `S`: the Schur complement formula. -/
structure PivInv (A X : Matrix ρ κ E) (S : Finset (ρ × κ)) : Prop where
  fst_inj : ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x = y
  snd_inj : ∀ x ∈ S, ∀ y ∈ S, x.2 = y.2 → x = y
  ker : ∀ v : ρ × κ → E, (∀ x ∈ S, ∑ y ∈ S, A x.1 y.2 * v y = 0) → ∀ y ∈ S, v y = 0
  rowComb : ∀ i ∉ pivRows S, ∃ c : ρ × κ → E, (∀ y ∈ S, A i y.2 = ∑ x ∈ S, c x * A x.1 y.2) ∧
    ∀ j ∉ pivCols S, X i j = A i j - ∑ x ∈ S, c x * A x.1 j

/-- Before any pivot. -/
theorem pivInv_empty (A : Matrix ρ κ E) : PivInv A A ∅ where
  fst_inj := by simp
  snd_inj := by simp
  ker := by simp
  rowComb _ _ := ⟨0, by simp, fun _ _ => by simp⟩

variable {A X : Matrix ρ κ E} {S : Finset (ρ × κ)}

omit [DecidableEq κ] in
/-- A pair outside the pivot rows is not a pivot. -/
theorem not_mem_of_not_mem_pivRows {p : ρ × κ} (hi : p.1 ∉ pivRows S) : p ∉ S :=
  fun hp => hi (mem_pivRows.2 ⟨p, hp, rfl⟩)

omit [DecidableEq ρ] [DecidableEq κ] in
/-- A combination over the pivots with one more pivot `p` inserted. -/
theorem sum_comb (c : ρ × κ → E) (v : ρ × κ → E) (r : ρ) (T : Finset (ρ × κ)) :
    ∑ y ∈ T, A r y.2 * v y - ∑ x ∈ S, c x * ∑ y ∈ T, A x.1 y.2 * v y =
      ∑ y ∈ T, (A r y.2 - ∑ x ∈ S, c x * A x.1 y.2) * v y := by
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- **Elimination step.** The invariant is preserved by a step at a nonzero pivot. -/
theorem PivInv.step (h : PivInv A X S) {p : ρ × κ} (hi : p.1 ∉ pivRows S)
    (hj : p.2 ∉ pivCols S) (hs : X p.1 p.2 ≠ 0) :
    PivInv A (schurStep X S p) (insert p S) := by
  have hpS := not_mem_of_not_mem_pivRows hi
  obtain ⟨c₀, hc₀1, hc₀2⟩ := h.rowComb p.1 hi
  have hX₀ := hc₀2 p.2 hj
  refine ⟨fun x hx y hy e => ?_, fun x hx y hy e => ?_, fun v hv => ?_, fun i hi' => ?_⟩
  · rcases mem_insert.1 hx with hx | hx <;> rcases mem_insert.1 hy with hy | hy
    · rw [hx, hy]
    · exact absurd (mem_pivRows.2 ⟨y, hy, (hx ▸ e).symm⟩) hi
    · exact absurd (mem_pivRows.2 ⟨x, hx, hy ▸ e⟩) hi
    · exact h.fst_inj x hx y hy e
  · rcases mem_insert.1 hx with hx | hx <;> rcases mem_insert.1 hy with hy | hy
    · rw [hx, hy]
    · exact absurd (mem_pivCols.2 ⟨y, hy, (hx ▸ e).symm⟩) hj
    · exact absurd (mem_pivCols.2 ⟨x, hx, hy ▸ e⟩) hj
    · exact h.snd_inj x hx y hy e
  · have e1 : ∑ x ∈ S, c₀ x * ∑ y ∈ insert p S, A x.1 y.2 * v y = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [hv x (mem_insert_of_mem hx), mul_zero]
    have e2 := hv p (mem_insert_self _ _)
    have e3 := sum_comb (A := A) (S := S) c₀ v p.1 (insert p S)
    rw [e1, e2, sub_zero, sum_insert hpS, ← hX₀,
      Finset.sum_eq_zero fun y hy => by rw [← hc₀1 y hy, sub_self, zero_mul], add_zero] at e3
    have hvp : v p = 0 := (mul_eq_zero.1 e3.symm).resolve_left hs
    have hS : ∀ x ∈ S, ∑ y ∈ S, A x.1 y.2 * v y = 0 := fun x hx => by
      have := hv x (mem_insert_of_mem hx)
      rwa [sum_insert hpS, hvp, mul_zero, zero_add] at this
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact hvp
    · exact h.ker v hS y hy
  · have hiS : i ∉ pivRows S := fun hm => hi' (by
      obtain ⟨x, hx, rfl⟩ := mem_pivRows.1 hm
      exact mem_pivRows.2 ⟨x, mem_insert_of_mem hx, rfl⟩)
    have hip : i ≠ p.1 := fun e => hi' (mem_pivRows.2 ⟨p, mem_insert_self _ _, e.symm⟩)
    obtain ⟨c, hc1, hc2⟩ := h.rowComb i hiS
    set t := X i p.2 * (X p.1 p.2)⁻¹
    set c' : ρ × κ → E := fun x => if x = p then t else c x - t * c₀ x
    have hsum : ∀ g : ρ × κ → E, ∑ x ∈ insert p S, c' x * g x =
        t * g p + (∑ x ∈ S, c x * g x - t * ∑ x ∈ S, c₀ x * g x) := fun g => by
      rw [sum_insert hpS, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      · simp [c']
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hxp : x ≠ p := fun e => hpS (e ▸ hx)
        simp only [c', hxp, ↓reduceIte, sub_mul, mul_assoc]
    refine ⟨c', fun y hy => ?_, fun j hj' => ?_⟩
    · rw [hsum fun x => A x.1 y.2]
      rcases mem_insert.1 hy with rfl | hy
      · have e4 := hc2 y.2 hj
        have e5 : ∑ x ∈ S, c x * A x.1 y.2 = A i y.2 - X i y.2 := by rw [e4]; abel
        have e6 : ∑ x ∈ S, c₀ x * A x.1 y.2 = A y.1 y.2 - X y.1 y.2 := by rw [hX₀]; abel
        have : t * X y.1 y.2 = X i y.2 := by
          simp only [t, mul_assoc, inv_mul_cancel₀ hs, mul_one]
        rw [e5, e6, ← this]; noncomm_ring
      · rw [← hc1 y hy, ← hc₀1 y hy]; noncomm_ring
    · have hjS : j ∉ pivCols S := fun hm => hj' (by
        obtain ⟨x, hx, rfl⟩ := mem_pivCols.1 hm
        exact mem_pivCols.2 ⟨x, mem_insert_of_mem hx, rfl⟩)
      have hX : schurStep X S p i j = X i j - X i p.2 * (X p.1 p.2)⁻¹ * X p.1 j := by
        simp [schurStep, hi', hj']
      rw [hX, hsum fun x => A x.1 j, hc2 j hjS, hc₀2 j hjS]
      simp only [t, mul_assoc]
      noncomm_ring

/-- The number of pivots is at most the number of rows. -/
theorem PivInv.card_le [Fintype ρ] (h : PivInv A X S) : S.card ≤ Fintype.card ρ := by
  have : (S.image Prod.fst).card = S.card :=
    card_image_of_injOn fun x hx y hy e => h.fst_inj x hx y hy e
  rw [← this]
  exact card_le_univ _

/-- Extension by zero of a function on the pivots. -/
def extPiv (f : S → E) : ρ × κ → E := fun y => if hy : y ∈ S then f ⟨y, hy⟩ else 0

/-- Sums over the pivots of a function extended by zero. -/
theorem sum_extPiv (g : ρ × κ → E) (f : S → E) :
    ∑ y ∈ S, g y * extPiv f y = ∑ y : S, g y * f y := by
  rw [← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [extPiv, y.2]

/-- `A_{I,J}` is invertible. -/
theorem PivInv.isUnit_pivSq (h : PivInv A X S) : IsUnit (pivSq A S) := by
  rw [isUnit_iff_mulVec_eq_zero]
  intro f hf
  funext y
  have := h.ker (extPiv f) (fun x hx => by
    rw [sum_extPiv]
    exact congrFun hf ⟨x, hx⟩) y y.2
  simpa [extPiv, y.2] using this

/-- `A_{I,J}` has zero left kernel. -/
theorem PivInv.left_ker (h : PivInv A X S) (w : ρ × κ → E)
    (hw : ∀ y ∈ S, ∑ x ∈ S, w x * A x.1 y.2 = 0) : ∀ x ∈ S, w x = 0 := by
  obtain ⟨u, hu⟩ := h.isUnit_pivSq
  have hz : (fun x : S => w x) ᵥ* pivSq A S = 0 := by
    funext y
    change ∑ x : S, w x * A x.1.1 y.1.2 = 0
    rw [Finset.sum_coe_sort S (fun x => w x * A x.1 y.1.2)]
    exact hw y y.2
  have := congrArg (fun r => r ᵥ* (↑u⁻¹ : Matrix S S E)) hz
  simp only [vecMul_vecMul, ← hu, Units.mul_inv, vecMul_one, zero_vecMul] at this
  intro x hx
  exact congrFun this ⟨x, hx⟩

/-- The equations of `I` can be solved for the unknowns of `J`. -/
theorem PivInv.solve (h : PivInv A X S) (b : ρ → E) :
    ∃ v : ρ × κ → E, ∀ x ∈ S, ∑ y ∈ S, A x.1 y.2 * v y = b x.1 := by
  obtain ⟨u, hu⟩ := h.isUnit_pivSq
  refine ⟨extPiv ((↑u⁻¹ : Matrix S S E) *ᵥ fun x => b x.1.1), fun x hx => ?_⟩
  rw [sum_extPiv]
  have := congrFun (show pivSq A S *ᵥ ((↑u⁻¹ : Matrix S S E) *ᵥ fun x => b x.1.1) =
    fun x => b x.1.1 by rw [mulVec_mulVec, ← hu, Units.mul_inv, one_mulVec]) ⟨x, hx⟩
  exact this

/-- If the remaining row `i` vanishes, row `i` of `A` is a combination of the pivot rows. -/
theorem PivInv.row_comb (h : PivInv A X S) {i : ρ} (hi : i ∉ pivRows S)
    (hz : ∀ j ∉ pivCols S, X i j = 0) :
    ∃ c : ρ × κ → E, ∀ j, A i j = ∑ x ∈ S, c x * A x.1 j := by
  obtain ⟨c, hc1, hc2⟩ := h.rowComb i hi
  refine ⟨c, fun j => ?_⟩
  by_cases hj : j ∈ pivCols S
  · obtain ⟨y, hy, rfl⟩ := mem_pivCols.1 hj
    exact hc1 y hy
  · have := hc2 j hj
    rw [hz j hj] at this
    exact (sub_eq_zero.1 this.symm)

/-- If the remaining column `j` vanishes, column `j` of `A` is a combination of the pivot
columns. -/
theorem PivInv.col_comb (h : PivInv A X S) {j : κ} (hj : j ∉ pivCols S)
    (hz : ∀ i ∉ pivRows S, X i j = 0) :
    ∃ d : ρ × κ → E, ∀ i, A i j = ∑ y ∈ S, A i y.2 * d y := by
  obtain ⟨d, hd⟩ := h.solve fun r => A r j
  refine ⟨d, fun i => ?_⟩
  by_cases hi : i ∈ pivRows S
  · obtain ⟨x, hx, rfl⟩ := mem_pivRows.1 hi
    exact (hd x hx).symm
  · obtain ⟨c, hc1, hc2⟩ := h.rowComb i hi
    have e := hc2 j hj
    rw [hz i hi] at e
    rw [sub_eq_zero.1 e.symm, Finset.sum_congr rfl fun x hx => by rw [← hd x hx]]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hc1 y hy, Finset.sum_mul]
    simp only [mul_assoc]

end SkewFields
