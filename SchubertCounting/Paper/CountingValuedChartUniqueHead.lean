module

public import SchubertCounting.Paper.CountingValuedChartUpper
public import SchubertCounting.Paper.CountingChartsInverse

/-! # The first factor of a distinguished chart path -/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K : Type*} [DivisionRing K]

/-- Distinct permutations have disjoint upper orbits. -/
theorem upperOrbit_perm_eq {a b : Equiv.Perm (Fin n)} {F : Matrix (Fin n) (Fin n) K}
    (ha : InUpperOrbit a F) (hb : InUpperOrbit b F) : a = b := by
  obtain ⟨X, U, hX, hU, heX⟩ := ha
  obtain ⟨Y, V, hY, hV, heY⟩ := hb
  obtain ⟨Xi, hXi, hXiX, -⟩ := hX.exists_inv
  obtain ⟨Vi, hVi, -, hVVi⟩ := hV.exists_inv
  have he : (Xi * Y) * permBlock b = permBlock a * (U * Vi) := calc
    (Xi * Y) * permBlock b = Xi * (Y * permBlock b * (V * Vi)) := by
      rw [hVVi, Matrix.mul_one, Matrix.mul_assoc]
    _ = Xi * (Y * permBlock b * V) * Vi := by simp only [Matrix.mul_assoc]
    _ = (Xi * X) * permBlock a * (U * Vi) := by
      rw [← heY, heX]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hXiX, Matrix.one_mul]
  refine perm_eq_of_forall_le fun k => ?_
  have hk := congrFun (congrFun he (a k)) k
  rw [mul_permBlock_apply, permBlock_mul_apply, Equiv.symm_apply_apply] at hk
  by_contra hlt
  rw [(hXi.mul hY).1 _ _ (lt_of_not_ge hlt)] at hk
  exact ((hU.mul hVi).2 k).ne_zero hk.symm

/-- Left multiplication by an upper matrix preserves an upper orbit. -/
theorem InUpperOrbit.upper_mul_left {a : Equiv.Perm (Fin n)} {X Y : Matrix (Fin n) (Fin n) K}
    (hY : InUpperOrbit a Y) (hX : InUpperBorel X) : InUpperOrbit a (X * Y) := by
  obtain ⟨U, V, hU, hV, rfl⟩ := hY
  exact ⟨X * U, V, hX.mul hU, hV, by simp only [Matrix.mul_assoc]⟩

/-- The first coefficient in the upper swap factorization of a chart path is determined
by the full flag whenever the simple reflection is a left ascent of the suffix. -/
theorem firstShearParameter_eq (i : Fin (n - 1)) {τ : Equiv.Perm (Fin n)}
    (hτ : τ.symm (letterLeft i) < τ.symm (letterRight i))
    {Y Y' C : Matrix (Fin n) (Fin n) K} (hY : InUpperOrbit τ Y)
    (hY' : InUpperOrbit τ Y') (hC : InUpperBorel C) {t t' : K}
    (he : shear (letterLeft i) (letterRight i) t * permBlock (adjSwap i) * Y * C =
      shear (letterLeft i) (letterRight i) t' * permBlock (adjSwap i) * Y') : t = t' := by
  let P : Matrix (Fin n) (Fin n) K := permBlock (adjSwap i)
  let X (x : K) := (shear (letterLeft i) (letterRight i) x : Matrix (Fin n) (Fin n) K)
  let U (x : K) := (shear (letterRight i) (letterLeft i) x : Matrix (Fin n) (Fin n) K)
  have hP : P * P = 1 := permBlock_adjSwap_mul_self i
  have hX (x y : K) : X x * X y = X (x + y) := shear_mul_shear (letterLeft_ne_letterRight i) x y
  have h0 : X 0 = 1 := shear_zero _ _
  have hConj (x : K) : P * X x * P = U x := by
    change permBlock (adjSwap i) * shear (letterLeft i) (letterRight i) x * P = _
    rw [permBlock_mul_shear, Matrix.mul_assoc, hP, Matrix.mul_one]
    simp only [U, adjSwap, Equiv.swap_apply_left, Equiv.swap_apply_right]
  change X t * P * Y * C = X t' * P * Y' at he
  have hYX : U (t - t') * Y * C = Y' := calc
    _ = P * (X (-t') * X t) * P * Y * C := by
      rw [hX, neg_add_eq_sub, hConj]
    _ = P * X (-t') * (X t * P * Y * C) := by simp only [Matrix.mul_assoc]
    _ = P * X (-t') * (X t' * P * Y') := by rw [he]
    _ = (P * (X (-t') * X t') * P) * Y' := by simp only [Matrix.mul_assoc]
    _ = Y' := by rw [hX, neg_add_cancel, h0, Matrix.mul_one, hP, Matrix.one_mul]
  by_contra hne
  have hU : InUpperOrbit (adjSwap i) (U (t - t')) := by
    obtain ⟨A, B, hA, hB, h⟩ :=
      shear_eq_upper_swap_upper i (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
    exact ⟨A, B, hA, hB, h⟩
  have hNew : InUpperOrbit (adjSwap i * τ) Y' := by
    rw [← hYX]
    exact (upperOrbit_mul_simple i hτ hU hY).mul_upper hC
  have hs : adjSwap i * τ = τ := upperOrbit_perm_eq hNew hY'
  have hh : adjSwap i = 1 := mul_right_cancel (show adjSwap i * τ = 1 * τ by rwa [one_mul])
  have ha := congrArg (fun p : Equiv.Perm (Fin n) => p (letterLeft i)) hh
  exact (letterLeft_ne_letterRight i) (by
    simpa only [adjSwap, Equiv.swap_apply_left, Equiv.Perm.one_apply] using ha.symm)

end Counting
