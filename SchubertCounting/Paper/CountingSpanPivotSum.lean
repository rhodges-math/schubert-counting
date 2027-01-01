module

public import SchubertCounting.Paper.CountingSpanPair
public import Mathlib.Data.List.Perm.Basic

/-! # Pivot sums of row sets

The pivot sum obtained by clearing a list of independent rows depends on the set of rows.
It suffices to interchange two consecutive rows using the symmetric two-row correction.
-/

@[expose] public section

namespace Counting

variable {ι K Γ : Type*} [LinearOrder ι] [Fintype ι] [DivisionRing K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Each row in the sequence adds a new dimension to the space of preceding rows. -/
def IndependentRows : Submodule K (ι → K) → List (ι → K) → Prop
  | _, [] => True
  | W, r :: rs => r ∉ W ∧ IndependentRows (W ⊔ Submodule.span K {r}) rs

/-- The sum of pivot values for the rows processed in the prescribed order. -/
noncomputable def rowPivotSum (ν : AddValuation K (WithTop Γ)) :
    Submodule K (ι → K) → List (ι → K) → Γ
  | _, [] => 0
  | W, r :: rs => rowPivotValue ν W r + rowPivotSum ν (W ⊔ Submodule.span K {r}) rs

omit [Fintype ι] [LinearOrder ι] in
/-- Independence of a pair over the preceding space is symmetric. -/
theorem row_not_mem_sup_swap {W : Submodule K (ι → K)} {r s : ι → K} (hr : r ∉ W)
    (hs : s ∉ W ⊔ Submodule.span K {r}) : r ∉ W ⊔ Submodule.span K {s} := by
  intro h
  obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp h
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have hc : c ≠ 0 := by
    intro e
    have hu' : u = r := by simpa [e] using he
    exact hr (hu' ▸ hu)
  have hdiff : r - u = c • s := by rw [← he]; abel
  have hrecover : s = c⁻¹ • (r - u) := by
    rw [hdiff, smul_smul, inv_mul_cancel₀ hc, one_smul]
  apply hs
  rw [hrecover]
  apply Submodule.smul_mem
  exact Submodule.sub_mem (W ⊔ Submodule.span K {r})
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self r)) (Submodule.mem_sup_left hu)

omit [Fintype ι] [LinearOrder ι] in
/-- Interchanging the next two rows preserves independence over the preceding space. -/
theorem IndependentRows.swap {W : Submodule K (ι → K)} {r s : ι → K} {rs : List (ι → K)}
    (h : IndependentRows W (r :: s :: rs)) : IndependentRows W (s :: r :: rs) := by
  change r ∉ W ∧ s ∉ (W ⊔ Submodule.span K {r}) ∧
    IndependentRows (W ⊔ Submodule.span K {r} ⊔ Submodule.span K {s}) rs at h
  change s ∉ W ∧ r ∉ (W ⊔ Submodule.span K {s}) ∧
    IndependentRows (W ⊔ Submodule.span K {s} ⊔ Submodule.span K {r}) rs
  exact ⟨mt Submodule.mem_sup_left h.2.1, row_not_mem_sup_swap h.1 h.2.1,
    by rw [show W ⊔ Submodule.span K {s} ⊔ Submodule.span K {r} =
      W ⊔ Submodule.span K {r} ⊔ Submodule.span K {s} by ac_rfl]; exact h.2.2⟩

/-- Interchanging consecutive independent rows leaves their pivot sum unchanged. -/
theorem rowPivotSum_swap (ν : AddValuation K (WithTop Γ)) {W : Submodule K (ι → K)}
    {r s : ι → K} {rs : List (ι → K)} (h : IndependentRows W (r :: s :: rs)) :
    rowPivotSum ν W (r :: s :: rs) = rowPivotSum ν W (s :: r :: rs) := by
  have h' := h.swap
  have he := rowPairDefect_comm ν h.1 h'.1 h.2.1 h'.2.1
  have hspace : W ⊔ Submodule.span K {s} ⊔ Submodule.span K {r} =
      W ⊔ Submodule.span K {r} ⊔ Submodule.span K {s} := by ac_rfl
  simp only [rowPivotSum, hspace]
  rw [← sub_eq_zero]
  simp only [rowPairDefect] at he
  calc _ = (rowPivotValue ν (W ⊔ Submodule.span K {r}) s - rowPivotValue ν W s) -
        (rowPivotValue ν (W ⊔ Submodule.span K {s}) r - rowPivotValue ν W r) := by abel
    _ = 0 := sub_eq_zero.mpr he

/-- The pivot sum of independent rows is invariant under any reordering of the rows. -/
theorem rowPivotSum_perm (ν : AddValuation K (WithTop Γ)) {W : Submodule K (ι → K)}
    {xs ys : List (ι → K)} (p : xs.Perm ys) (h : IndependentRows W xs) :
    IndependentRows W ys ∧ rowPivotSum ν W xs = rowPivotSum ν W ys := by
  induction p generalizing W with
  | nil => exact ⟨h, rfl⟩
  | cons r _ ih =>
    obtain ⟨hi, he⟩ := ih h.2
    exact ⟨⟨h.1, hi⟩, by simp only [rowPivotSum, he]⟩
  | swap => exact ⟨h.swap, rowPivotSum_swap ν h⟩
  | trans _ _ ih ih' =>
    obtain ⟨hi, he⟩ := ih h
    obtain ⟨hi', he'⟩ := ih' hi
    exact ⟨hi', he.trans he'⟩

end Counting
