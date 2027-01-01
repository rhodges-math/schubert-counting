module

public import SchubertCounting.Paper.CountingFPOptInterior
public import SchubertCounting.Paper.CountingRankSecondSub

/-!
# Pivot positions in a shift-stable window

Window rows are ordered first by coordinate and then by degree. In a reduced column basis,
a pivot is the leading position of a vector of the span. This characterizes the pivot positions
intrinsically and gives their consecutive degrees in each coordinate.
-/

@[expose] public section

namespace Counting.OptFP

open Matrix SkewFields

private theorem finProdFinEquiv_lt_of_fst {m n : ℕ} {a b : Fin m × Fin n} (h : a.1 < b.1) :
    finProdFinEquiv a < finProdFinEquiv b := by
  change a.2.val + n * a.1.val < b.2.val + n * b.1.val
  have h₁ : a.2.val + n * a.1.val < n + n * a.1.val := Nat.add_lt_add_right a.2.isLt _
  have h₂ : n + n * a.1.val ≤ n * b.1.val := by
    rw [Nat.add_comm, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h)
  omega

/-- The standard flattening uses coordinate order before degree order. -/
theorem windowIndex_lt {m n : ℕ} {a b : Fin m × Fin n} :
    finProdFinEquiv a < finProdFinEquiv b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact iff_of_true (finProdFinEquiv_lt_of_fst h) (Or.inl h)
  · constructor
    · intro hlt
      refine Or.inr ⟨h, ?_⟩
      change a.2.val + n * a.1.val < b.2.val + n * b.1.val at hlt
      rw [h] at hlt
      exact Nat.lt_of_add_lt_add_right hlt
    · rintro (hh | ⟨_, hh⟩)
      · exact False.elim (hh.ne h)
      · change a.2.val + n * a.1.val < b.2.val + n * b.1.val
        rw [h]
        exact Nat.add_lt_add_right hh _
  · exact iff_of_false (not_lt_of_gt (finProdFinEquiv_lt_of_fst h))
      (by rintro (hh | ⟨hh, _⟩); exacts [asymm h hh, h.ne hh.symm])

variable {D : Type} [DivisionRing D] {s l : ℕ} {J : Type*} [Fintype J]

/-- The normalized columns have pivots precisely at the leading positions of their span. -/
theorem windowPivot_iff [DecidableEq J]
    (B : Matrix (Fin s × Fin (2 * l)) J D) (rows : J → Fin s × Fin (2 * l))
    (hId : B.submatrix rows id = 1)
    (hLead : ∀ q j, finProdFinEquiv q < finProdFinEquiv (rows j) → B q j = 0)
    (p : Fin s × Fin (2 * l)) :
    p ∈ Set.range rows ↔ ∃ z ∈ LinearMap.range (mulVecRight B),
      (∀ q, finProdFinEquiv q < finProdFinEquiv p → z q = 0) ∧ z p ≠ 0 := by
  constructor
  · rintro ⟨j, rfl⟩
    have hm : B.col j ∈ LinearMap.range (mulVecRight B) := by
      rw [range_mulVecRight_eq_span]
      exact Submodule.subset_span ⟨j, rfl⟩
    refine ⟨B.col j, hm, fun q hq => hLead q j hq, ?_⟩
    change (B.submatrix rows id) j j ≠ 0
    rw [hId, Matrix.one_apply_eq]
    exact one_ne_zero
  · rintro ⟨z, ⟨v, rfl⟩, hz, hne⟩
    by_contra hp
    have hcoord : (B *ᵥ v) ∘ rows = v := by
      change B.submatrix rows id *ᵥ v = v
      rw [hId, Matrix.one_mulVec]
    apply hne
    change (∑ j, B p j * v j) = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases lt_trichotomy (finProdFinEquiv (rows j)) (finProdFinEquiv p) with hj | hj | hj
    · have hv : v j = 0 := (congrFun hcoord j).symm.trans (hz (rows j) hj)
      rw [hv, mul_zero]
    · exact False.elim (hp ⟨j, finProdFinEquiv.injective hj⟩)
    · rw [hLead p j hj, zero_mul]

private theorem winShift_apply (z : Win D s l) (q : Fin s × Fin (2 * l)) :
    (winShift s l *ᵥ z) q =
      if h : 0 < q.2.val then z (q.1, ⟨q.2.val - 1, by have := q.2.isLt; omega⟩) else 0 := by
  simpa only [winShift, Nat.cast_one, Nat.succ_le_iff] using
    truncMat_diag_mulVec (D := D) (fun _ : Fin s => (1 : ℕ)) z q

/-- Applying the shift advances every pivot below the end of its coordinate by one slot. -/
theorem windowPivot_succ [DecidableEq J]
    {B : Matrix (Fin s × Fin (2 * l)) J D} {rows : J → Fin s × Fin (2 * l)}
    (hId : B.submatrix rows id = 1)
    (hLead : ∀ q j, finProdFinEquiv q < finProdFinEquiv (rows j) → B q j = 0)
    (hStable : ShiftStable l (LinearMap.range (mulVecRight B))) {i : Fin s} {t : Fin (2 * l)}
    (hp : (i, t) ∈ Set.range rows) (ht : t.val + 1 < 2 * l) :
    (i, ⟨t.val + 1, ht⟩) ∈ Set.range rows := by
  obtain ⟨z, hz, hz0, hzne⟩ := (windowPivot_iff B rows hId hLead (i, t)).mp hp
  let q : Fin s × Fin (2 * l) := (i, ⟨t.val + 1, ht⟩)
  apply (windowPivot_iff B rows hId hLead q).mpr
  refine ⟨winShift s l *ᵥ z, hStable ⟨z, hz, rfl⟩, fun a ha => ?_, ?_⟩
  · rw [winShift_apply]
    split_ifs with h
    · apply hz0
      rcases windowIndex_lt.mp ha with ha | ⟨hi, ht'⟩
      · exact windowIndex_lt.mpr (Or.inl ha)
      · refine windowIndex_lt.mpr (Or.inr ⟨hi, ?_⟩)
        change a.2.val < t.val + 1 at ht'
        change a.2.val - 1 < t.val
        omega
    · rfl
  · rw [winShift_apply, dite_eq_left (by change 0 < t.val + 1; omega)]
    have he : (⟨t.val + 1 - 1, by have := t.isLt; omega⟩ : Fin (2 * l)) = t := by
      apply Fin.ext
      change t.val + 1 - 1 = t.val
      omega
    simpa only [q, he] using hzne

/-- The uppermost slot is a pivot in every coordinate of an interior window. -/
theorem windowPivot_last [DecidableEq J] {B : Matrix (Fin s × Fin (2 * l)) J D}
    {rows : J → Fin s × Fin (2 * l)} (hl : 0 < l) (hId : B.submatrix rows id = 1)
    (hLead : ∀ q j, finProdFinEquiv q < finProdFinEquiv (rows j) → B q j = 0)
    (hInterior : IsInterior l (winPre l (LinearMap.range (mulVecRight B)))) (i : Fin s) :
    (i, lastSlot hl) ∈ Set.range rows := by
  apply (windowPivot_iff B rows hId hLead _).mpr
  refine ⟨Pi.single (i, lastSlot hl) 1, ((interior_range_iff hl B).mp hInterior).1 i, ?_, ?_⟩
  · intro q hq
    exact Pi.single_eq_of_ne (fun e => hq.ne (congrArg finProdFinEquiv e)) _
  · rw [Pi.single_eq_same]
    exact one_ne_zero

/-- The selected first pivot and shift stability give all degree slots above it. -/
theorem windowPivot_of_le [DecidableEq J]
    {B : Matrix (Fin s × Fin (2 * l)) J D} {rows : J → Fin s × Fin (2 * l)}
    (hId : B.submatrix rows id = 1)
    (hLead : ∀ q j, finProdFinEquiv q < finProdFinEquiv (rows j) → B q j = 0)
    (hStable : ShiftStable l (LinearMap.range (mulVecRight B))) {i : Fin s} {p t : Fin (2 * l)}
    (hp : (i, p) ∈ Set.range rows) (hpt : p ≤ t) :
    (i, t) ∈ Set.range rows := by
  have h : ∀ n ≥ p.val, ∀ hn : n < 2 * l, (i, (⟨n, hn⟩ : Fin (2 * l))) ∈ Set.range rows := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => hp
    | succ n _ ih =>
      intro hn'
      exact windowPivot_succ hId hLead hStable (ih (by omega)) hn'
  exact h t.val hpt t.isLt

end Counting.OptFP

