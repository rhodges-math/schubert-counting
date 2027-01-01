module

public import SchubertCounting.Paper.CountingTriangleLatticeTranspose
public import SchubertCounting.Paper.CountingTriangleLatticeSquare

/-! # Adjacent row exchanges of the intrinsic pivots -/

@[expose] public section

namespace Counting

open Matrix

variable {m : ℕ} {K Γ V : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V]

namespace LowerBruhatForm

variable {A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}

private theorem pivot_at_perm (F : LowerBruhatForm (m := m) (K := K) A)
    (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) (j : Fin (m + 1)) :
    F.pivotValues ν ψ (F.perm j) = ψ (val0 ν (F.upper.val j j)) := by
  simp [pivotValues]

/-- An adjacent row exchange affects only the two exchanged pivots. With increasing pivot
columns, it applies the reflection determined by the lower-root coefficient. With decreasing
pivot columns, it leaves their values fixed. The resulting pivots are read in the original
row labels. -/
theorem row_exchange_pivots (F : LowerBruhatForm (m := m) (K := K) A)
    (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) (i : Fin m) :
    let l := letterLeft (n := m + 1) i
    let r := letterRight (n := m + 1) i
    let s := adjSwap (n := m + 1) i
    let a := F.pivotValues ν ψ
    let b := matrixPivotValues ν ψ (permMatrixUnit K (m + 1) s * A) ∘ s
    (∀ j, j ≠ l → j ≠ r → b j = a j) ∧
    (b l, b r) = if F.perm.symm l < F.perm.symm r then
      valuedPivotReflect ν ψ (F.lower.val r l) (a l, a r) else (a l, a r) := by
  classical
  intro l r s a b
  let P := permMatrixUnit K (m + 1) s
  let z := F.lower.val r l
  let pl := F.upper.val (F.perm.symm l) (F.perm.symm l)
  let pr := F.upper.val (F.perm.symm r) (F.perm.symm r)
  have hP : P⁻¹ = P := inv_eq_of_mul_eq_one_right (Units.ext
    (permBlock_adjSwap_mul_self (n := m + 1) i))
  have hswap : pivotTranspose (P * A) = pivotTranspose A * P := by
    rw [pivotTranspose_mul, pivotTranspose_perm, hP]
  obtain ⟨Ft, hperm, htail⟩ := F.exists_transposeForm
  have hdiag (j) : ψ (val0 ν (Ft.upper.val j j)) = a j := by
    rw [htail, F.lowerUni.2, mul_one]
    rfl
  have hrat : upperColumnRatio Ft.upper i = pl * z * pr⁻¹ := by
    change Ft.upper.val l r * (Ft.upper.val r r)⁻¹ = _
    rw [htail, htail, F.lowerUni.2, mul_one]
  have hL : s l = r := Equiv.swap_apply_left l r
  have hR : s r = l := Equiv.swap_apply_right l r
  have hs (j) : s (s j) = j := Equiv.swap_apply_self l r j
  have hval (G : LowerBruhatForm (pivotTranspose A * P)) (j) :
      b j = G.pivotValues ν ψ (G.perm (s j)) := by
    change matrixPivotValues ν ψ (P * A) (s j) = _
    calc
      _ = matrixPivotValues ν ψ (pivotTranspose (pivotTranspose A * P)) (s j) := by
        rw [← hswap, pivotTranspose_twice]
      _ = ψ (val0 ν (G.upper.val (s j) (s j))) := G.matrixPivotValues_transpose ν ψ (s j)
      _ = _ := (pivot_at_perm G ν ψ (s j)).symm
  have hsel (h : Ft.perm r < Ft.perm l ∨ upperColumnRatio Ft.upper i = 0) : b = a := by
    obtain ⟨G, hsPerm, _, hpv⟩ := Ft.column_select ν ψ i h
    funext j
    rw [hval G j, hpv, hsPerm, Equiv.Perm.mul_apply, hs, pivot_at_perm, hdiag]
  by_cases hlt : F.perm.symm l < F.perm.symm r
  · rw [ite_eq_left hlt]
    by_cases hz : z = 0
    · have hr : upperColumnRatio Ft.upper i = 0 := by rw [hrat, hz, mul_zero, zero_mul]
      have hb := hsel (.inr hr)
      refine ⟨fun j _ _ => congrFun hb j, ?_⟩
      change (b l, b r) = valuedPivotReflect ν ψ z (a l, a r)
      rw [hb, valuedPivotReflect, ite_eq_left hz]
    have hlne : pl ≠ 0 := (F.upperBorel.2 _).ne_zero
    have hrne : pr ≠ 0 := (F.upperBorel.2 _).ne_zero
    have hn : upperColumnRatio Ft.upper i ≠ 0 := by
      rw [hrat]
      exact mul_ne_zero (mul_ne_zero hlne hz) (inv_ne_zero hrne)
    have hlt' : Ft.perm l < Ft.perm r := by rw [hperm]; exact hlt
    obtain ⟨G, hg, _, η, ex, hel, her⟩ := Ft.column_omit ν ψ i hlt' hn
    have hq : ψ (val0 ν (upperColumnRatio Ft.upper i)⁻¹) =
        a r - a l - ψ (val0 ν z) := by
      rw [val0_inv ν hn, hrat, val0_mul ν (mul_ne_zero hlne hz) (inv_ne_zero hrne),
        val0_mul ν hlne hz, val0_inv ν hrne]
      simp only [map_neg, map_add, a, pivotValues]
      change -(ψ (val0 ν pl) + ψ (val0 ν z) + -ψ (val0 ν pr)) = _
      abel
    refine ⟨fun j hjl hjr => ?_, ?_⟩
    · have hs' : s j = j := adjSwap_apply_of_ne (n := m + 1) i hjl hjr
      rw [hval G j, hs', hg]
      have hfixed := ex.fixed (Ft.perm j)
        (by rw [hel]; exact Ft.perm.injective.ne hjl)
        (by rw [her]; exact Ft.perm.injective.ne hjr)
      exact hfixed.trans ((pivot_at_perm Ft ν ψ j).trans (hdiag j))
    · have hbL : b l = a r - ψ (val0 ν z) := by
        rw [hval G l, hL, hg]
        have hx := ex.right_xi
        rw [hel, her, pivot_at_perm, hdiag, hq] at hx
        rw [hx]
        abel
      have hbR : b r = a l + ψ (val0 ν z) := by
        rw [hval G r, hR, hg]
        have hx := ex.left_xi
        rw [hel, her, pivot_at_perm, hdiag, hq] at hx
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

end LowerBruhatForm
end Counting
