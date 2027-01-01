module

public import SchubertCounting.Paper.CountingTriangleLatticeDivisionRow

/-! # The row-column exchange square over a valued division ring -/

@[expose] public section

namespace Counting

open Matrix

variable {m : ℕ} {D Γ V : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ

/-- A lower shear at another position does not alter an adjacent lower entry. -/
private theorem divisionLowerCoeff_mul_shear {B : Matrix (Fin (m + 1)) (Fin (m + 1)) D}
    (hB : IsLowerUni B) (i : Fin m) {u v : Fin (m + 1)} {t : D}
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

/-- The two horizontal arrows of the exchange square have a common reflection
parameter, or one pair of opposite vertices agrees. All labels are original row labels. -/
theorem divisionRing_row_column_compatible {A : U} (B : LowerBruhatForm A)
    (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (i j : Fin m) :
    let l := letterLeft (n := m + 1) i
    let r := letterRight (n := m + 1) i
    let s := adjSwap (n := m + 1) i
    let Q := permMatrixUnit D (m + 1) (adjSwap (n := m + 1) j)
    let a := B.pivotValues ν ψ
    let b := divisionRingOrderedPivotValues ν ψ A s
    let a' := divisionRingOrderedPivotValues ν ψ (A * Q) 1
    let b' := divisionRingOrderedPivotValues ν ψ (A * Q) s
    (∃ u : WithTop Γ, (b l, b r) = pivotReflectWithTop ψ u (a l, a r) ∧
      (b' l, b' r) = pivotReflectWithTop ψ u (a' l, a' r)) ∨
      (b l, b r) = (a' l, a' r) ∨ (a l, a r) = (b' l, b' r) := by
  classical
  intro l r s Q a b a' b'
  let L := letterLeft (n := m + 1) j
  let R := letterRight (n := m + 1) j
  let t := adjSwap (n := m + 1) j
  let z := B.lower.val r l
  let asc := B.perm.symm l < B.perm.symm r
  let same := (B.perm L = l ∧ B.perm R = r) ∨ (B.perm L = r ∧ B.perm R = l)
  have hb : (b l, b r) = if asc then valuedPivotReflect ν ψ z (a l, a r) else (a l, a r) := by
    exact (B.divisionRing_row_exchange_pivots ν ψ i).2
  have hb' (G : LowerBruhatForm (A * Q)) :
      (b' l, b' r) = if G.perm.symm l < G.perm.symm r then
        valuedPivotReflect ν ψ (G.lower.val r l) (a' l, a' r) else (a' l, a' r) := by
    dsimp only [a', b', s]
    rw [G.gaussianValues_one ν ψ]
    exact (G.divisionRing_row_exchange_pivots ν ψ i).2
  have hp (u v : Fin (m + 1)) : B.perm.symm u = v ↔ B.perm v = u := by
    constructor
    · intro h
      rw [← h, Equiv.apply_symm_apply]
    · intro h
      rw [← h, Equiv.symm_apply_apply]
  have common (G : LowerBruhatForm (A * Q))
      (ho : G.perm.symm l < G.perm.symm r ↔ asc) (hz : G.lower.val r l = z) :
      ∃ u : WithTop Γ, (b l, b r) = pivotReflectWithTop ψ u (a l, a r) ∧
        (b' l, b' r) = pivotReflectWithTop ψ u (a' l, a' r) := by
    rw [hb, hb' G, hz]
    by_cases h : asc
    · rw [ite_eq_left h, ite_eq_left (ho.mpr h)]
      exact ⟨ν z, valuedPivotReflect_eq_withTop ν ψ z _, valuedPivotReflect_eq_withTop ν ψ z _⟩
    · rw [ite_eq_right h, ite_eq_right (fun he => h (ho.mp he))]
      exact ⟨⊤, by simp, by simp⟩
  by_cases hsel : B.perm R < B.perm L ∨ upperColumnRatio B.upper j = 0
  · obtain ⟨G, hG, hlow, hpv⟩ := B.column_select ν ψ j hsel
    have hae : a' = a := by
      dsimp only [a']
      rw [G.gaussianValues_one ν ψ, hpv]
    by_cases hS : same
    · right
      rcases hS with ⟨hL, hR⟩ | ⟨hL, hR⟩
      · right
        have hdec : ¬ G.perm.symm l < G.perm.symm r := by
          rw [hG]
          change ¬ t (B.perm.symm l) < t (B.perm.symm r)
          rw [(hp l L).mpr hL, (hp r R).mpr hR]
          change ¬ Equiv.swap L R L < Equiv.swap L R R
          rw [Equiv.swap_apply_left L R, Equiv.swap_apply_right L R]
          exact lt_asymm (letterLeft_lt_letterRight (n := m + 1) j)
        rw [hb' G, ite_eq_right hdec, hae]
      · left
        have hdec : ¬ asc := by
          change ¬ B.perm.symm l < B.perm.symm r
          rw [(hp l R).mpr hR, (hp r L).mpr hL]
          exact lt_asymm (letterLeft_lt_letterRight (n := m + 1) j)
        rw [hb, ite_eq_right hdec, hae]
    · left
      apply common G
      · rw [hG]
        change t (B.perm.symm l) < t (B.perm.symm r) ↔ B.perm.symm l < B.perm.symm r
        apply adjSwap_order_preserved j
        · intro h
          exact hS (.inl ⟨(hp l L).mp h.1, (hp r R).mp h.2⟩)
        · intro h
          exact hS (.inr ⟨(hp r L).mp h.2, (hp l R).mp h.1⟩)
      · rw [hlow]
        exact divisionLowerCoeff_mul_shear B.lowerUni i hsel (fun h => hS (.inr h))
  · have hlt : B.perm L < B.perm R := lt_of_le_of_ne
      (le_of_not_gt (fun h => hsel (.inl h)))
      (B.perm.injective.ne (letterLeft_ne_letterRight (n := m + 1) j))
    have hne : upperColumnRatio B.upper j ≠ 0 := fun h => hsel (.inr h)
    let q := (upperColumnRatio B.upper j)⁻¹
    obtain ⟨G, hG, hlow, η, e, heL, heR⟩ := B.column_omit ν ψ j hlt hne
    by_cases hS : same
    · have hf : B.perm L = l ∧ B.perm R = r := hS.resolve_right fun h => by
        have hf := hlt
        rw [h.1, h.2] at hf
        exact lt_asymm (letterLeft_lt_letterRight (n := m + 1) i) hf
      have hp' : asc := by
        change B.perm.symm l < B.perm.symm r
        rw [(hp l L).mpr hf.1, (hp r R).mpr hf.2]
        exact letterLeft_lt_letterRight (n := m + 1) j
      have hpG : G.perm.symm l < G.perm.symm r := by rw [hG]; exact hp'
      have hq : q ≠ 0 := inv_ne_zero hne
      have hlow' : G.lower.val r l = z + q := by
        rw [hlow, hf.1, hf.2, mul_shear_entry, ite_eq_left rfl, B.lowerUni.2, one_mul]
      have ha' : (a' l, a' r) = valuedPivotReflect ν ψ q (a l, a r) := by
        dsimp only [a']
        rw [G.gaussianValues_one ν ψ, valuedPivotReflect, ite_eq_right hq]
        apply Prod.ext
        · have he := e.left_xi
          rw [heL, heR, hf.1, hf.2] at he
          exact he
        · have he := e.right_xi
          rw [heL, heR, hf.1, hf.2] at he
          exact he
      rw [hb, hb' G, ite_eq_left hp', ite_eq_left hpG, hlow', ha']
      exact valuedPivotSquare_compatible_withTop ν ψ z hq (a l, a r)
    · left
      apply common G (by rw [hG])
      rw [hlow]
      exact divisionLowerCoeff_mul_shear B.lowerUni i (.inl hlt) (fun h => hS (.inl ⟨h.2, h.1⟩))

end LowerBruhatForm

/-- Compatibility in the exchange square, stated entirely in terms of ordered pivot values. -/
theorem divisionRing_compatible_exchanges (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (A : U) (i j : Fin m) :
    let l := letterLeft (n := m + 1) i
    let r := letterRight (n := m + 1) i
    let s := adjSwap (n := m + 1) i
    let Q := permMatrixUnit D (m + 1) (adjSwap (n := m + 1) j)
    let a := divisionRingOrderedPivotValues ν ψ A 1
    let b := divisionRingOrderedPivotValues ν ψ A s
    let a' := divisionRingOrderedPivotValues ν ψ (A * Q) 1
    let b' := divisionRingOrderedPivotValues ν ψ (A * Q) s
    (∃ u : WithTop Γ, (b l, b r) = pivotReflectWithTop ψ u (a l, a r) ∧
      (b' l, b' r) = pivotReflectWithTop ψ u (a' l, a' r)) ∨
      (b l, b r) = (a' l, a' r) ∨ (a l, a r) = (b' l, b' r) := by
  obtain ⟨B, _⟩ := exists_lowerBruhatForm_gaussian A
  simpa only [B.gaussianValues_one ν ψ] using B.divisionRing_row_column_compatible ν ψ i j

end Counting
