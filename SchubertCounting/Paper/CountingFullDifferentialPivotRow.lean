module

public import SchubertCounting.Paper.CountingFullDifferentialPivotValues

/-! # Logarithmic pivots under adjacent row exchanges -/

@[expose] public section

namespace Counting

open Matrix FullDifferential

variable {m : ℕ} {k K V : Type*} [CommRing k] [Field K] [Algebra k K] [AddCommGroup V]
    [Module K V] [Module k V]

namespace LowerBruhatForm

/-- An adjacent row exchange affects only the two exchanged pivots. With increasing pivot
columns, it applies the reflection determined by the lower-root coefficient. With decreasing
pivot columns, it leaves their differentials fixed. The resulting pivots are read in the original
row labels. -/
theorem log_row_exchange {A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (F : LowerBruhatForm (m := m) (K := K) A)
    (D : Derivation k K V) (i : Fin m) :
    let l := letterLeft (n := m + 1) i
    let r := letterRight (n := m + 1) i
    let s := adjSwap (n := m + 1) i
    let a := F.logPivots D
    let b := matrixLogPivots D (permMatrixUnit K (m + 1) s * A) ∘ s
    (∀ j, j ≠ l → j ≠ r → b j = a j) ∧
    (b l, b r) = if F.perm.symm l < F.perm.symm r then
      logPivotReflect D (F.lower.val r l) (a l, a r) else (a l, a r) := by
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
  have hdiag (j) : logDerivative D (Ft.upper.val j j) = a j := by
    rw [htail, F.lowerUni.2, mul_one]
    rfl
  have hrat : upperColumnRatio Ft.upper i = pl * z * pr⁻¹ := by
    change Ft.upper.val l r * (Ft.upper.val r r)⁻¹ = _
    rw [htail, htail, F.lowerUni.2, mul_one]
  have hL : s l = r := Equiv.swap_apply_left l r
  have hR : s r = l := Equiv.swap_apply_right l r
  have hs (j) : s (s j) = j := Equiv.swap_apply_self l r j
  have hval (G : LowerBruhatForm (pivotTranspose A * P)) (j) :
      b j = G.logPivots D (G.perm (s j)) := by
    change matrixLogPivots D (P * A) (s j) = _
    calc
      _ = matrixLogPivots D (pivotTranspose (pivotTranspose A * P)) (s j) := by
        rw [← hswap, pivotTranspose_twice]
      _ = logDerivative D (G.upper.val (s j) (s j)) := matrixLogPivots_transpose D G (s j)
      _ = _ := (logPivots_at_perm D G (s j)).symm
  have hsel (h : Ft.perm r < Ft.perm l ∨ upperColumnRatio Ft.upper i = 0) : b = a := by
    obtain ⟨G, hsPerm, _, hpv⟩ := Ft.log_column_select D i h
    funext j
    rw [hval G j, hpv, hsPerm, Equiv.Perm.mul_apply, hs, logPivots_at_perm, hdiag]
  by_cases hlt : F.perm.symm l < F.perm.symm r
  · rw [ite_eq_left hlt]
    by_cases hz : z = 0
    · have hr : upperColumnRatio Ft.upper i = 0 := by rw [hrat, hz, mul_zero, zero_mul]
      have hb := hsel (.inr hr)
      refine ⟨fun j _ _ => congrFun hb j, ?_⟩
      change (b l, b r) = logPivotReflect D z (a l, a r)
      rw [hb, logPivotReflect, ite_eq_left hz]
    have hlne : pl ≠ 0 := (F.upperBorel.2 _).ne_zero
    have hrne : pr ≠ 0 := (F.upperBorel.2 _).ne_zero
    have hn : upperColumnRatio Ft.upper i ≠ 0 := by
      rw [hrat]
      exact mul_ne_zero (mul_ne_zero hlne hz) (inv_ne_zero hrne)
    have hlt' : Ft.perm l < Ft.perm r := by rw [hperm]; exact hlt
    obtain ⟨G, hg, _, η, ex, hel, her⟩ := Ft.log_column_omit D i hlt' hn
    have hq : logDerivative D (upperColumnRatio Ft.upper i)⁻¹ =
        a r - a l - logDerivative D z := by
      rw [logDerivative_inv D hn, hrat,
          logDerivative_mul D (mul_ne_zero hlne hz) (inv_ne_zero hrne),
        logDerivative_mul D hlne hz, logDerivative_inv D hrne]
      simp only [a, logPivots]
      abel
    refine ⟨fun j hjl hjr => ?_, ?_⟩
    · have hs' : s j = j := adjSwap_apply_of_ne (n := m + 1) i hjl hjr
      rw [hval G j, hs', hg]
      have hfixed := ex.fixed (Ft.perm j)
        (by rw [hel]; exact Ft.perm.injective.ne hjl)
        (by rw [her]; exact Ft.perm.injective.ne hjr)
      exact hfixed.trans ((logPivots_at_perm D Ft j).trans (hdiag j))
    · have hbL : b l = a r - logDerivative D z := by
        rw [hval G l, hL, hg]
        have hx := ex.right_xi
        rw [hel, her, logPivots_at_perm, hdiag, hq] at hx
        rw [hx]
        abel
      have hbR : b r = a l + logDerivative D z := by
        rw [hval G r, hR, hg]
        have hx := ex.left_xi
        rw [hel, her, logPivots_at_perm, hdiag, hq] at hx
        rw [hx]
        abel
      rw [hbL, hbR]
      change (_, _) = logPivotReflect D z (a l, a r)
      simp [logPivotReflect, hz, pivotReflect]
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
