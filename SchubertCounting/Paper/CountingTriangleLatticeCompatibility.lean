module

public import SchubertCounting.Paper.CountingTriangleLatticeGlobal

/-! # Compatibility of the pivot pairs in an exchange square -/

@[expose] public section

namespace Counting

open Matrix

variable {Γ V : Type*} [AddCommGroup Γ] [AddCommGroup V]

/-- A reflection by a finite increment, with the infinite increment acting identically. -/
noncomputable def pivotReflectWithTop (ψ : Γ →+ V) (u : WithTop Γ) (a : V × V) : V × V := by
  classical
  exact if u = ⊤ then a else pivotReflect (ψ (u.untopD 0)) a

/-- Reflection by the top value is the identity. -/
@[simp] theorem pivotReflectWithTop_top (ψ : Γ →+ V) (a : V × V) :
    pivotReflectWithTop ψ ⊤ a = a := by simp [pivotReflectWithTop]

/-- Reflection by a finite value is reflection by its image. -/
@[simp] theorem pivotReflectWithTop_coe (ψ : Γ →+ V) (u : Γ) (a : V × V) :
    pivotReflectWithTop ψ (u : WithTop Γ) a = pivotReflect (ψ u) a := by
  simp [pivotReflectWithTop]

variable {K : Type*} [DivisionRing K] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The valued reflection is the reflection by the value. -/
theorem valuedPivotReflect_eq_withTop (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (t : K) (a : V × V) :
    valuedPivotReflect ν ψ t a = pivotReflectWithTop ψ (ν t) a := by
  by_cases ht : t = 0
  · simp [ht, valuedPivotReflect]
  · rw [← coe_val0 ν ht]
    simp [valuedPivotReflect, ht]

/-- The common parameter in the local omission case is a value in the original value group. -/
theorem valuedPivotSquare_compatible_withTop
    (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) (z : K) {q : K} (hq : q ≠ 0)
    (a : V × V) :
    let a' := valuedPivotReflect ν ψ q a
    let b := valuedPivotReflect ν ψ z a
    let b' := valuedPivotReflect ν ψ (z + q) a'
    (∃ u : WithTop Γ, b = pivotReflectWithTop ψ u a ∧ b' = pivotReflectWithTop ψ u a') ∨
      b = a' ∨ a = b' := by
  intro a' b b'
  rcases lt_trichotomy (ν z) (ν q) with h | h | h
  · left
    refine ⟨ν z, valuedPivotReflect_eq_withTop ν ψ z a, ?_⟩
    change valuedPivotReflect ν ψ (z + q) a' = _
    rw [valuedPivotReflect_eq_withTop, ν.map_add_eq_of_lt_left h]
  · right
    left
    change valuedPivotReflect ν ψ z a = valuedPivotReflect ν ψ q a
    simp only [valuedPivotReflect_eq_withTop, h]
  · right
    right
    change a = valuedPivotReflect ν ψ (z + q) a'
    rw [valuedPivotReflect_eq_withTop, ν.map_add_eq_of_lt_right h, ← valuedPivotReflect_eq_withTop]
    simpa only [a', valuedPivotReflect, ite_eq_right hq] using (pivotReflect_involutive _ a).symm

section Field

variable {m : ℕ} {F : Type*} [Field F]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) F)ˣ

private theorem orderedPivotValues_adjSwap (ν : AddValuation F (WithTop Γ)) (ψ : Γ →+ V)
    (A : U) (i : Fin m) :
    orderedPivotValues ν ψ A (adjSwap (n := m + 1) i) =
      matrixPivotValues ν ψ (permMatrixUnit F (m + 1) (adjSwap (n := m + 1) i) * A) ∘
        adjSwap (n := m + 1) i := by
  unfold orderedPivotValues
  rw [← map_inv]
  rfl

namespace LowerBruhatForm

/-- The two horizontal arrows of the exchange square have a common reflection
parameter, or one pair of opposite vertices agrees. All labels are original row labels. -/
theorem row_column_compatible {A : U} (B : LowerBruhatForm A)
    (ν : AddValuation F (WithTop Γ)) (ψ : Γ →+ V) (i j : Fin m) :
    let l := letterLeft (n := m + 1) i
    let r := letterRight (n := m + 1) i
    let s := adjSwap (n := m + 1) i
    let Q := permMatrixUnit F (m + 1) (adjSwap (n := m + 1) j)
    let a := B.pivotValues ν ψ
    let b := orderedPivotValues ν ψ A s
    let a' := orderedPivotValues ν ψ (A * Q) 1
    let b' := orderedPivotValues ν ψ (A * Q) s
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
    dsimp only [b, s]
    rw [orderedPivotValues_adjSwap]
    exact (B.row_exchange_pivots ν ψ i).2
  have hb' (G : LowerBruhatForm (A * Q)) :
      (b' l, b' r) = if G.perm.symm l < G.perm.symm r then
        valuedPivotReflect ν ψ (G.lower.val r l) (a' l, a' r) else (a' l, a' r) := by
    dsimp only [a', b', s]
    rw [orderedPivotValues_adjSwap, orderedPivotValues_one, matrixPivotValues_eq ν ψ G]
    exact (G.row_exchange_pivots ν ψ i).2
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
      rw [orderedPivotValues_one, matrixPivotValues_eq ν ψ G, hpv]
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
        exact lowerCoeff_mul_shear B.lowerUni i hsel (fun h => hS (.inr h))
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
        rw [orderedPivotValues_one, matrixPivotValues_eq ν ψ G, valuedPivotReflect, ite_eq_right hq]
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
      exact lowerCoeff_mul_shear B.lowerUni i (.inl hlt) (fun h => hS (.inl ⟨h.2, h.1⟩))

end LowerBruhatForm

end Field
end Counting
