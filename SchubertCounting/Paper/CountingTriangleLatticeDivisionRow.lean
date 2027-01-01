module

public import SchubertCounting.Paper.CountingTriangleLatticeAntiTranspose
public import SchubertCounting.Paper.CountingTriangleLatticeCompatibility

/-! # Adjacent row exchanges over a valued division ring -/

@[expose] public section

namespace Counting

open MulOpposite

variable {m : ℕ} {D Γ V : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V]

/-- The opposite division ring carries the same values on the underlying elements. -/
def oppositeAddValuation (ν : AddValuation D (WithTop Γ)) : AddValuation Dᵐᵒᵖ (WithTop Γ) :=
  AddValuation.of (ν ∘ unop) ν.map_zero ν.map_one
    (fun x y => ν.map_add x.unop y.unop) (fun x y => by
      change ν (y.unop * x.unop) = ν x.unop + ν y.unop
      rw [ν.map_mul, add_comm])

namespace LowerBruhatForm

local notation "U" R => (Matrix (Fin (m + 1)) (Fin (m + 1)) R)ˣ

private theorem pivot_at_opposite_perm {A : U D} (F : LowerBruhatForm A)
    (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (j : Fin (m + 1)) :
    F.pivotValues ν ψ (F.perm j) = ψ (val0 ν (F.upper.val j j)) := by
  simp only [pivotValues, Equiv.symm_apply_apply]

/-- Only the two adjacent rows can change their pivots. In increasing pivot-column
order their change is the reflection at the lower-root coefficient. -/
theorem divisionRing_row_exchange_pivots {A : U D} (F : LowerBruhatForm A)
    (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (i : Fin m) :
    let l := letterLeft (n := m + 1) i
    let r := letterRight (n := m + 1) i
    let s := adjSwap (n := m + 1) i
    let a := F.pivotValues ν ψ
    let b := divisionRingOrderedPivotValues ν ψ A s
    (∀ j, j ≠ l → j ≠ r → b j = a j) ∧
    (b l, b r) = if F.perm.symm l < F.perm.symm r then
      valuedPivotReflect ν ψ (F.lower.val r l) (a l, a r) else (a l, a r) := by
  classical
  intro l r s a b
  let P := permMatrixUnit D (m + 1) s
  let Q := permMatrixUnit Dᵐᵒᵖ (m + 1) s
  let f := RingEquiv.refl Dᵐᵒᵖ
  let g := ((RingEquiv.op f.symm).trans (RingEquiv.opOp D).symm)
  let w := oppositeAddValuation ν
  let z := F.lower.val r l
  let pl := F.upper.val (F.perm.symm l) (F.perm.symm l)
  let pr := F.upper.val (F.perm.symm r) (F.perm.symm r)
  have hP : P⁻¹ = P := inv_eq_of_mul_eq_one_right (Units.ext
    (permBlock_adjSwap_mul_self (n := m + 1) i))
  have hQ : Q⁻¹ = Q := inv_eq_of_mul_eq_one_right (Units.ext
    (permBlock_adjSwap_mul_self (n := m + 1) i))
  have hswap : pivotAntiTranspose f (P * A) = pivotAntiTranspose f A * Q := by
    rw [pivotAntiTranspose_mul, pivotAntiTranspose_perm, hQ]
  obtain ⟨Ft, hperm, htail⟩ := F.exists_antiTransposeForm f
  have hdiag (j) : ψ (val0 w (Ft.upper.val j j)) = a j := by
    rw [htail, F.lowerUni.2, op_one, map_one, mul_one]
    rfl
  have hrat : upperColumnRatio Ft.upper i = (op pl : Dᵐᵒᵖ) * op z * (op pr)⁻¹ := by
    change Ft.upper.val l r * (Ft.upper.val r r)⁻¹ = _
    rw [htail, htail, F.lowerUni.2, op_one, map_one, mul_one]
    rfl
  have hL : s l = r := Equiv.swap_apply_left l r
  have hR : s r = l := Equiv.swap_apply_right l r
  have hs (j) : s (s j) = j := Equiv.swap_apply_self l r j
  have hb (j) : b j = divisionRingOrderedPivotValues ν ψ (P * A) 1 (s j) := by
    have h := divisionRingOrderedPivotValues_perm_left ν ψ A s 1
    rw [hP, mul_one] at h
    simpa only [Function.comp_apply, hs] using (congrFun h (s j)).symm
  have hval (G : LowerBruhatForm (pivotAntiTranspose f A * Q)) (j) :
      b j = G.pivotValues w ψ (G.perm (s j)) := by
    rw [hb, ← pivotAntiTranspose_inverse f (P * A), hswap]
    exact (G.gaussianValues_antiTranspose g w ν (fun _ => rfl) ψ (s j)).trans
      (pivot_at_opposite_perm G w ψ (s j)).symm
  have hsel (h : Ft.perm r < Ft.perm l ∨ upperColumnRatio Ft.upper i = 0) : b = a := by
    obtain ⟨G, hsPerm, _, hpv⟩ := Ft.column_select w ψ i h
    funext j
    rw [hval G j, hpv, hsPerm, Equiv.Perm.mul_apply, hs, pivot_at_opposite_perm, hdiag]
  by_cases hlt : F.perm.symm l < F.perm.symm r
  · rw [ite_eq_left hlt]
    by_cases hz : z = 0
    · have hr : upperColumnRatio Ft.upper i = 0 := by rw [hrat, hz, op_zero, mul_zero, zero_mul]
      have hb := hsel (.inr hr)
      refine ⟨fun j _ _ => congrFun hb j, ?_⟩
      change (b l, b r) = valuedPivotReflect ν ψ z (a l, a r)
      rw [hb, valuedPivotReflect, ite_eq_left hz]
    have hlne : (op pl : Dᵐᵒᵖ) ≠ 0 := fun h => (F.upperBorel.2 _).ne_zero (op_injective h)
    have hrne : (op pr : Dᵐᵒᵖ) ≠ 0 := fun h => (F.upperBorel.2 _).ne_zero (op_injective h)
    have hzne : (op z : Dᵐᵒᵖ) ≠ 0 := fun h => hz (op_injective h)
    have hn : upperColumnRatio Ft.upper i ≠ 0 := by
      rw [hrat]
      exact mul_ne_zero (mul_ne_zero hlne hzne) (inv_ne_zero hrne)
    have hlt' : Ft.perm l < Ft.perm r := by rw [hperm]; exact hlt
    obtain ⟨G, hg, _, η, ex, hel, her⟩ := Ft.column_omit w ψ i hlt' hn
    have hq : ψ (val0 w (upperColumnRatio Ft.upper i)⁻¹) =
        a r - a l - ψ (val0 ν z) := by
      rw [val0_inv w hn, hrat, val0_mul w (mul_ne_zero hlne hzne) (inv_ne_zero hrne),
        val0_mul w hlne hzne, val0_inv w hrne]
      simp only [map_neg, map_add]
      change -(ψ (val0 ν pl) + ψ (val0 ν z) + -ψ (val0 ν pr)) =
        ψ (val0 ν pr) - ψ (val0 ν pl) - ψ (val0 ν z)
      abel
    refine ⟨fun j hjl hjr => ?_, ?_⟩
    · have hs' : s j = j := adjSwap_apply_of_ne (n := m + 1) i hjl hjr
      rw [hval G j, hs', hg]
      have hfixed := ex.fixed (Ft.perm j)
        (by rw [hel]; exact Ft.perm.injective.ne hjl)
        (by rw [her]; exact Ft.perm.injective.ne hjr)
      exact hfixed.trans ((pivot_at_opposite_perm Ft w ψ j).trans (hdiag j))
    · have hbL : b l = a r - ψ (val0 ν z) := by
        rw [hval G l, hL, hg]
        have hx := ex.right_xi
        rw [hel, her, pivot_at_opposite_perm, hdiag, hq] at hx
        rw [hx]
        abel
      have hbR : b r = a l + ψ (val0 ν z) := by
        rw [hval G r, hR, hg]
        have hx := ex.left_xi
        rw [hel, her, pivot_at_opposite_perm, hdiag, hq] at hx
        rw [hx]
        abel
      rw [hbL, hbR]
      change (_, _) = valuedPivotReflect ν ψ z (a l, a r)
      simp [valuedPivotReflect, hz, pivotReflect]
  · rw [ite_eq_right hlt]
    have hne : F.perm.symm r ≠ F.perm.symm l :=
      F.perm.symm.injective.ne (letterLeft_ne_letterRight (n := m + 1) i).symm
    have hgt : Ft.perm r < Ft.perm l := by
      rw [hperm]
      exact lt_of_le_of_ne (le_of_not_gt hlt) hne
    have hb := hsel (.inl hgt)
    exact ⟨fun j _ _ => congrFun hb j, by rw [hb]⟩

/-- The adjacent exchange has a common parameter in the extended value group and
preserves the sum of the two pivot values. -/
theorem divisionRing_row_exchange_withTop {A : U D} (F : LowerBruhatForm A)
    (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (i : Fin m) :
    let l := letterLeft (n := m + 1) i
    let r := letterRight (n := m + 1) i
    let a := divisionRingOrderedPivotValues ν ψ A 1
    let b := divisionRingOrderedPivotValues ν ψ A (adjSwap (n := m + 1) i)
    (∀ j, j ≠ l → j ≠ r → b j = a j) ∧
    (b l, b r) = pivotReflectWithTop ψ
      (if F.perm.symm l < F.perm.symm r then ν (F.lower.val r l) else ⊤) (a l, a r) ∧
    b l + b r = a l + a r := by
  intro l r a b
  have h := F.divisionRing_row_exchange_pivots ν ψ i
  change (∀ j, j ≠ l → j ≠ r → b j = F.pivotValues ν ψ j) ∧
    (b l, b r) = if F.perm.symm l < F.perm.symm r then
      valuedPivotReflect ν ψ (F.lower.val r l) (F.pivotValues ν ψ l, F.pivotValues ν ψ r)
      else (F.pivotValues ν ψ l, F.pivotValues ν ψ r) at h
  rw [← F.gaussianValues_one ν ψ] at h
  refine ⟨h.1, ?_, ?_⟩
  · by_cases hc : F.perm.symm l < F.perm.symm r
    · simpa only [ite_eq_left hc, valuedPivotReflect_eq_withTop] using h.2
    · simpa [hc, pivotReflectWithTop] using h.2
  · let addPair (p : V × V) := p.1 + p.2
    have hs := congrArg addPair h.2
    by_cases hc : F.perm.symm l < F.perm.symm r
    · rw [ite_eq_left hc, valuedPivotReflect] at hs
      split_ifs at hs with hz
      · exact hs
      · change b l + b r =
          (a r - ψ (val0 ν (F.lower.val r l))) + (a l + ψ (val0 ν (F.lower.val r l))) at hs
        rw [hs]
        abel
    · simpa only [ite_eq_right hc] using hs

end LowerBruhatForm

end Counting
