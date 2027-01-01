module

public import SchubertCounting.Paper.CountingFPOptWindowBasis

/-!
# The interior test on the reduced column basis

On the pivot rows of a reduced basis, a vector reads off its coefficients. The highest
coordinate vectors therefore belong to the span exactly when they occur as columns.
The lower-degree condition is a zero test on the first slots.
-/

@[expose] public section

namespace Counting.OptFP

open Matrix SkewFields

variable {D : Type} [DivisionRing D] {s l : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

/-- Evaluating a linear combination on the normalized rows recovers its coefficients. -/
theorem windowPivot_coeffs {B : Matrix (Fin s × Fin (2 * l)) J D}
    {rows : J → Fin s × Fin (2 * l)} (hId : B.submatrix rows id = 1) (v : J → D) :
    (B *ᵥ v) ∘ rows = v := by
  change B.submatrix rows id *ᵥ v = v
  rw [hId, Matrix.one_mulVec]

/-- An elementary column in the span of a reduced basis is a basis column. -/
theorem single_mem_windowRange_iff {B : Matrix (Fin s × Fin (2 * l)) J D}
    {rows : J → Fin s × Fin (2 * l)} (hId : B.submatrix rows id = 1)
    (p : Fin s × Fin (2 * l)) :
    Pi.single p (1 : D) ∈ LinearMap.range (mulVecRight B) ↔
      ∃ j, rows j = p ∧ ∀ i, i ≠ p → B i j = 0 := by
  have hInj : Function.Injective rows := by
    intro i j h
    by_contra hne
    have he₁ : B (rows i) i = 1 := by
      change (B.submatrix rows id) i i = 1
      rw [hId, Matrix.one_apply_eq]
    have he₂ : B (rows j) i = 0 := by
      change (B.submatrix rows id) j i = 0
      rw [hId, Matrix.one_apply_ne (fun hji => hne hji.symm)]
    rw [h, he₂] at he₁
    exact zero_ne_one he₁
  constructor
  · rintro ⟨v, hv⟩
    change B *ᵥ v = Pi.single p 1 at hv
    have hval (j : J) : v j = (Pi.single p (1 : D) : Win D s l) (rows j) := by
      rw [← hv]
      exact (congrFun (windowPivot_coeffs hId v) j).symm
    have hex : ∃ j, rows j = p := by
      by_contra! h
      have hZero : v = 0 := funext fun j => by rw [hval, Pi.single_eq_of_ne (h j), Pi.zero_apply]
      rw [hZero, Matrix.mulVec_zero] at hv
      have he := congrFun hv p
      rw [Pi.zero_apply, Pi.single_eq_same] at he
      exact zero_ne_one he
    obtain ⟨j, hj⟩ := hex
    have hvec : v = Pi.single j (1 : D) := by
      funext b
      rw [hval, ← hj, Pi.single_apply, Pi.single_apply]
      have he : rows b = rows j ↔ b = j := hInj.eq_iff
      simp only [he]
    refine ⟨j, hj, fun i hi => ?_⟩
    rw [hvec, Matrix.mulVec_single_one] at hv
    have he := congrFun hv i
    rwa [Pi.single_eq_of_ne hi] at he
  · rintro ⟨j, rfl, hj⟩
    refine ⟨Pi.single j 1, ?_⟩
    rw [mulVecRight_apply, Matrix.mulVec_single_one]
    funext i
    by_cases h : i = rows j
    · subst i
      rw [Pi.single_eq_same]
      change (B.submatrix rows id) j j = 1
      rw [hId, Matrix.one_apply_eq]
    · rw [Pi.single_eq_of_ne h]
      exact hj i h

/-- Interior is checked by the highest-coordinate columns and lowest-coordinate zeros. -/
theorem interior_normRange_iff (hl : 0 < l) {B : Matrix (Fin s × Fin (2 * l)) J D}
    {rows : J → Fin s × Fin (2 * l)} (hId : B.submatrix rows id = 1) :
    IsInterior l (winPre l (LinearMap.range (mulVecRight B))) ↔
      (∀ i : Fin s, ∃ j, rows j = (i, lastSlot hl) ∧
        ∀ a, a ≠ (i, lastSlot hl) → B a j = 0) ∧
      ∀ (i : Fin s) (j : J), B (i, firstSlot hl) j = 0 := by
  simp only [interior_range_iff hl B, single_mem_windowRange_iff hId]

end Counting.OptFP

