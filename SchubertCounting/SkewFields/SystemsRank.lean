module

public import SchubertCounting.SkewFields.SystemsPivot
public import SchubertCounting.SkewFields.RightRank

/-! # Ranks, independent rows and columns from complete elimination

Let elimination of `O : Matrix ρ κ E` over a division ring reach the pivots `P` with no nonzero
remaining entry (`SkewFields.PivInv O Y P` and `Y i j = 0` outside the pivot rows and columns).
Then:

* `SkewFields.PivInv.rows_span`, `SkewFields.PivInv.left_ker`: the pivot rows are independent
  and every row is a left combination of them;
* `SkewFields.PivInv.cols_span`, `SkewFields.PivInv.ker`: the pivot columns are independent and
  every column is a right combination of them;
* `SkewFields.PivInv.rightRank_eq`: the rank of `O` is the number of pivots.
-/

@[expose] public section

namespace SkewFields

open Matrix Finset MulOpposite Module

variable {E : Type*} [DivisionRing E] {ρ κ : Type*} [Fintype κ] [DecidableEq ρ] [DecidableEq κ]
  {O Y : Matrix ρ κ E} {P : Finset (ρ × κ)}

omit [Fintype κ] in
/-- After complete elimination every row is a left combination of the pivot rows. -/
theorem PivInv.rows_span (h : PivInv O Y P)
    (hz : ∀ i j, i ∉ pivRows P → j ∉ pivCols P → Y i j = 0) (i : ρ) :
    ∃ c : ρ × κ → E, ∀ j, O i j = ∑ x ∈ P, c x * O x.1 j := by
  by_cases hi : i ∈ pivRows P
  · obtain ⟨x₀, hx₀, rfl⟩ := mem_pivRows.1 hi
    refine ⟨fun x => if x = x₀ then 1 else 0, fun j => ?_⟩
    simp [ite_mul, hx₀]
  · exact h.row_comb hi fun j hj => hz i j hi hj

omit [Fintype κ] in
/-- After complete elimination every column is a right combination of the pivot columns. -/
theorem PivInv.cols_span (h : PivInv O Y P)
    (hz : ∀ i j, i ∉ pivRows P → j ∉ pivCols P → Y i j = 0) (j : κ) :
    ∃ d : ρ × κ → E, ∀ i, O i j = ∑ y ∈ P, O i y.2 * d y := by
  by_cases hj : j ∈ pivCols P
  · obtain ⟨y₀, hy₀, rfl⟩ := mem_pivCols.1 hj
    refine ⟨fun y => if y = y₀ then 1 else 0, fun i => ?_⟩
    simp [mul_ite, hy₀]
  · exact h.col_comb hj fun i hi => hz i j hi hj

/-- After complete elimination the rank of `O` is the number of pivots. -/
theorem PivInv.rightRank_eq (h : PivInv O Y P)
    (hz : ∀ i j, i ∉ pivRows P → j ∉ pivCols P → Y i j = 0) : rightRank O = P.card := by
  set v : P → ρ → E := fun y i => O i y.1.2
  have hli : LinearIndependent Eᵐᵒᵖ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg y
    have hk := h.ker (extPiv fun y => unop (g y)) (fun x _ => by
      rw [sum_extPiv]
      have := congrFun hg x.1
      simpa [v, Finset.sum_apply, smul_eq_mul_unop] using this) y y.2
    simpa [extPiv, y.2] using hk
  have hrange : LinearMap.range (mulVecRight O) = Submodule.span Eᵐᵒᵖ (Set.range v) := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      have e : mulVecRight O f = ∑ j, op (f j) • fun i => O i j := by
        ext i
        simp [mulVecRight_apply, mulVec, dotProduct, Finset.sum_apply, smul_eq_mul_unop]
      rw [e]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      obtain ⟨d, hd⟩ := h.cols_span hz j
      have e2 : (fun i => O i j) = ∑ y : P, op (d y) • v y := by
        ext i
        rw [hd i, ← Finset.sum_coe_sort P]
        simp [v, Finset.sum_apply, smul_eq_mul_unop]
      rw [e2]
      exact Submodule.sum_mem _ fun y _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      refine ⟨Pi.single y.1.2 1, ?_⟩
      ext i
      simp [mulVecRight_apply, v]
  rw [rightRank, hrange, finrank_span_eq_card hli, Fintype.card_coe]

end SkewFields
