module

public import SchubertCounting.Paper.CountingTriangleLatticeRow
public import SchubertCounting.Paper.CountingTriangleLatticeRectangles

/-! # The concrete row-column exchange square -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {K Γ V : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

omit [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V] in
/-- A lower shear at another position does not alter an adjacent lower entry. -/
theorem lowerCoeff_mul_shear {B : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hB : IsLowerUni B) (i : Fin m) {u v : Fin (m + 1)} {t : K}
    (h : v < u ∨ t = 0)
    (hne : ¬(u = letterRight (n := m + 1) i ∧ v = letterLeft (n := m + 1) i)) :
    (B * shear u v t) (letterRight (n := m + 1) i) (letterLeft (n := m + 1) i) =
      B (letterRight (n := m + 1) i) (letterLeft (n := m + 1) i) := by
  rw [mul_shear_entry]
  split_ifs with hv
  · rcases h with h | ht
    · have hneq : u ≠ letterRight (n := m + 1) i := fun hu => hne ⟨hu, hv.symm⟩
      have hlt := letterRight_lt_of (n := m + 1) i (hv.symm ▸ h) hneq
      rw [hB.1 _ _ hlt, zero_mul, add_zero]
    · rw [ht, mul_zero, add_zero]
  · rw [add_zero]

namespace LowerBruhatForm

/-- For an adjacent row and column exchange, the two routes across the square have
equal pivot tensor contributions. Row values on both routes use the original row labels. -/
theorem row_column_local_cost {A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (F : LowerBruhatForm (m := m) (K := K) A)
    (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) (i j : Fin m) :
    let s := adjSwap (n := m + 1) i
    let P := permMatrixUnit K (m + 1) s
    let Q := permMatrixUnit K (m + 1) (adjSwap (n := m + 1) j)
    let a := F.pivotValues ν ψ
    let b := matrixPivotValues ν ψ (P * A) ∘ s
    let a' := matrixPivotValues ν ψ (A * Q)
    let b' := matrixPivotValues ν ψ (P * (A * Q)) ∘ s
    pivotStepCost a b + pivotStepCost b b' = pivotStepCost a a' + pivotStepCost a' b' := by
  classical
  intro s P Q a b a' b'
  let l := letterLeft (n := m + 1) i
  let r := letterRight (n := m + 1) i
  let L := letterLeft (n := m + 1) j
  let R := letterRight (n := m + 1) j
  let t := adjSwap (n := m + 1) j
  let z := F.lower.val r l
  let asc := F.perm.symm l < F.perm.symm r
  let same := (F.perm L = l ∧ F.perm R = r) ∨ (F.perm L = r ∧ F.perm R = l)
  have hb := F.row_exchange_pivots ν ψ i
  change (∀ k, k ≠ l → k ≠ r → b k = a k) ∧
    (b l, b r) = if asc then valuedPivotReflect ν ψ z (a l, a r) else (a l, a r) at hb
  have hb' (G : LowerBruhatForm (A * Q)) :
      (∀ k, k ≠ l → k ≠ r → b' k = a' k) ∧
      (b' l, b' r) = if G.perm.symm l < G.perm.symm r then
        valuedPivotReflect ν ψ (G.lower.val r l) (a' l, a' r) else (a' l, a' r) := by
    dsimp only [a']
    rw [matrixPivotValues_eq ν ψ G]
    exact G.row_exchange_pivots ν ψ i
  have finish (G : LowerBruhatForm (A * Q))
      (he : pivotEdgeCost (a l, a r) (b l, b r) + pivotEdgeCost (b l, b r) (b' l, b' r) =
        pivotEdgeCost (a l, a r) (a' l, a' r) + pivotEdgeCost (a' l, a' r) (b' l, b' r)) :
      pivotStepCost a b + pivotStepCost b b' = pivotStepCost a a' + pivotStepCost a' b' :=
    pivotStepCost_square_of_pair (letterLeft_ne_letterRight (n := m + 1) i) a b a' b'
      (fun k hl hr => ⟨hb.1 k hl hr, (hb' G).1 k hl hr⟩) he
  have hp (u v : Fin (m + 1)) : F.perm.symm u = v ↔ F.perm v = u := by
    constructor
    · intro h
      rw [← h, Equiv.apply_symm_apply]
    · intro h
      rw [← h, Equiv.symm_apply_apply]
  have common (G : LowerBruhatForm (A * Q))
      (ho : G.perm.symm l < G.perm.symm r ↔ asc) (hz : G.lower.val r l = z) :
      pivotStepCost a b + pivotStepCost b b' = pivotStepCost a a' + pivotStepCost a' b' := by
    apply finish G
    rw [hb.2, (hb' G).2, hz]
    by_cases h : asc
    · rw [ite_eq_left h, ite_eq_left (ho.mpr h)]
      by_cases h0 : z = 0
      · simp [valuedPivotReflect, h0]
      · simpa only [valuedPivotReflect, ite_eq_right h0] using
          pivotSquare_cost (a l, a r) (pivotReflect (ψ (val0 ν z)) (a l, a r))
            (a' l, a' r) (pivotReflect (ψ (val0 ν z)) (a' l, a' r))
            (.inr (.inl ⟨ψ (val0 ν z), rfl, rfl⟩))
    · rw [ite_eq_right h, ite_eq_right (fun he => h (ho.mp he))]
      simp
  by_cases hsel : F.perm R < F.perm L ∨ upperColumnRatio F.upper j = 0
  · obtain ⟨G, hG, hlow, hpv⟩ := F.column_select ν ψ j hsel
    have hae : a' = a := by
      change matrixPivotValues ν ψ (A * Q) = a
      rw [matrixPivotValues_eq ν ψ G, hpv]
    by_cases hS : same
    · apply finish G
      rw [hae]
      rcases hS with ⟨hL, hR⟩ | ⟨hL, hR⟩
      · have hdec : ¬ G.perm.symm l < G.perm.symm r := by
          rw [hG]
          change ¬ t (F.perm.symm l) < t (F.perm.symm r)
          rw [(hp l L).mpr hL, (hp r R).mpr hR]
          change ¬ Equiv.swap L R L < Equiv.swap L R R
          rw [Equiv.swap_apply_left L R, Equiv.swap_apply_right L R]
          exact lt_asymm (letterLeft_lt_letterRight (n := m + 1) j)
        have hv := (hb' G).2
        rw [ite_eq_right hdec, hae] at hv
        rw [hv, pivotEdgeCost_reverse (a l, a r) (b l, b r)]
        simp
      · have hdec : ¬ asc := by
          change ¬ F.perm.symm l < F.perm.symm r
          rw [(hp l R).mpr hR, (hp r L).mpr hL]
          exact lt_asymm (letterLeft_lt_letterRight (n := m + 1) j)
        rw [hb.2, ite_eq_right hdec]
    · apply common G
      · rw [hG]
        change t (F.perm.symm l) < t (F.perm.symm r) ↔ F.perm.symm l < F.perm.symm r
        apply adjSwap_order_preserved j
        · intro h
          exact hS (.inl ⟨(hp l L).mp h.1, (hp r R).mp h.2⟩)
        · intro h
          exact hS (.inr ⟨(hp r L).mp h.2, (hp l R).mp h.1⟩)
      · rw [hlow]
        exact lowerCoeff_mul_shear F.lowerUni i hsel (fun h => hS (.inr h))
  · have hlt : F.perm L < F.perm R := lt_of_le_of_ne
      (le_of_not_gt (fun h => hsel (.inl h)))
      (F.perm.injective.ne (letterLeft_ne_letterRight (n := m + 1) j))
    have hne : upperColumnRatio F.upper j ≠ 0 := fun h => hsel (.inr h)
    let q := (upperColumnRatio F.upper j)⁻¹
    obtain ⟨G, hG, hlow, η, e, heL, heR⟩ := F.column_omit ν ψ j hlt hne
    by_cases hS : same
    · have hf : F.perm L = l ∧ F.perm R = r := hS.resolve_right fun h => by
        have hf := hlt
        rw [h.1, h.2] at hf
        exact lt_asymm (letterLeft_lt_letterRight (n := m + 1) i) hf
      have hp' : asc := by
        change F.perm.symm l < F.perm.symm r
        rw [(hp l L).mpr hf.1, (hp r R).mpr hf.2]
        exact letterLeft_lt_letterRight (n := m + 1) j
      have hpG : G.perm.symm l < G.perm.symm r := by rw [hG]; exact hp'
      have hq := inv_ne_zero hne
      have hlow' : G.lower.val r l = z + q := by
        rw [hlow, hf.1, hf.2, mul_shear_entry, ite_eq_left rfl, F.lowerUni.2, one_mul]
      have ha' : (a' l, a' r) = valuedPivotReflect ν ψ q (a l, a r) := by
        dsimp only [a']
        rw [matrixPivotValues_eq ν ψ G, valuedPivotReflect, ite_eq_right hq]
        apply Prod.ext
        · have he := e.left_xi
          rw [heL, heR, hf.1, hf.2] at he
          exact he
        · have he := e.right_xi
          rw [heL, heR, hf.1, hf.2] at he
          exact he
      apply finish G
      rw [hb.2, (hb' G).2, ite_eq_left hp', ite_eq_left hpG, hlow', ha']
      exact valuedPivotSquare_cost ν ψ z hq (a l, a r)
    · apply common G (by rw [hG])
      rw [hlow]
      exact lowerCoeff_mul_shear F.lowerUni i (.inl hlt) (fun h => hS (.inl ⟨h.2, h.1⟩))

end LowerBruhatForm
end Counting
