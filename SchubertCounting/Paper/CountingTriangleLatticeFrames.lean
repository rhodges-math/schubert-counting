module

public import SchubertCounting.Paper.CountingTriangleLatticeColumn
public import SchubertCounting.Paper.CountingTriangleLatticePivots

/-! # Adjacent column exchanges in lower Bruhat form -/

@[expose] public section

namespace Counting

open Matrix

/-- A lower unitriangular factor, a pivot permutation, and an upper triangular tail. -/
structure LowerBruhatForm {m : ℕ} {K : Type*} [DivisionRing K]
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) where
  /-- The lower unitriangular factor. -/
  lower : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ
  /-- The pivot permutation. -/
  perm : Equiv.Perm (Fin (m + 1))
  /-- The upper triangular factor. -/
  upper : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ
  /-- The lower factor is unitriangular. -/
  lowerUni : IsLowerUni lower.val
  /-- The upper tail is in the upper Borel. -/
  upperBorel : InUpperBorel upper.val
  /-- The factors represent the input matrix. -/
  factor_eq : A = lower * permMatrixUnit K (m + 1) perm * upper

namespace LowerBruhatForm

variable {m : ℕ} {K : Type*} [DivisionRing K]
  {A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
  {Γ V : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup V]

/-- The finite diagonal values of the tail, read in pivot row order. -/
def pivotValues (F : LowerBruhatForm (m := m) (K := K) A) (ν : AddValuation K (WithTop Γ))
    (ψ : Γ →+ V) :
    Fin (m + 1) → V :=
  fun j => ψ (val0 ν (F.upper.val (F.perm.symm j) (F.perm.symm j)))

private theorem pushColumnShear (ρ : Equiv.Perm (Fin (m + 1))) {i j : Fin (m + 1)}
    (h : i ≠ j) (t : K) :
    permMatrixUnit K (m + 1) ρ * shearMatrixUnit h t =
      shearMatrixUnit (fun e => h (ρ.injective e)) t * permMatrixUnit K (m + 1) ρ := by
  rw [← shearMatrixUnit_conj_perm]
  group

/-- Selection exchanges the pivot columns with the exact tail diagonal permutation. -/
theorem column_select_data (F : LowerBruhatForm (m := m) (K := K) A) (i : Fin m)
    (h : F.perm (letterRight (n := m + 1) i) < F.perm (letterLeft (n := m + 1) i) ∨
      upperColumnRatio F.upper i = 0) :
    ∃ G : LowerBruhatForm (A * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i)),
      G.perm = F.perm * adjSwap (n := m + 1) i ∧
      G.lower.val = F.lower.val * shear (F.perm (letterLeft (n := m + 1) i))
        (F.perm (letterRight (n := m + 1) i)) (upperColumnRatio F.upper i) ∧
      F.upper * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i) =
        simpleUpperUnit (n := m + 1) i (upperColumnRatio F.upper i) *
          permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i) * G.upper ∧
      ∀ j, G.upper.val j j =
        F.upper.val (adjSwap (n := m + 1) i j) (adjSwap (n := m + 1) i j) := by
  let l := letterLeft (n := m + 1) i
  let r := letterRight (n := m + 1) i
  let t := upperColumnRatio F.upper i
  let X : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ := simpleUpperUnit (n := m + 1) i t
  let P := permMatrixUnit K (m + 1)
  let s := adjSwap (n := m + 1) i
  let Y : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ :=
    shearMatrixUnit (fun e => letterLeft_ne_letterRight (n := m + 1) i (F.perm.injective e)) t
  obtain ⟨B, hB, hcol, hdiag⟩ := column_select_upper i F.upperBorel
  change F.upper * P s = X * P s * B at hcol
  have hY : IsLowerUni Y.val := by
    change IsLowerUni (shear (F.perm l) (F.perm r) t)
    rcases h with h | h
    · exact isLowerUni_shear h t
    · rw [show t = 0 from h, shear_zero]
      exact isLowerUni_one
  have he : A * P s = F.lower * Y * P (F.perm * s) * B := calc
    _ = F.lower * P F.perm * (F.upper * P s) := by
      simpa only [mul_assoc] using congrArg (· * P s) F.factor_eq
    _ = F.lower * (P F.perm * X) * P s * B := by rw [hcol]; simp only [mul_assoc]
    _ = _ := by
      rw [show P F.perm * X = Y * P F.perm from
        pushColumnShear F.perm (letterLeft_ne_letterRight (n := m + 1) i) t, map_mul]
      simp only [mul_assoc]
  let G : LowerBruhatForm (A * P s) :=
    ⟨F.lower * Y, F.perm * s, B, F.lowerUni.mul hY, hB, he⟩
  exact ⟨G, rfl, rfl, hcol, hdiag⟩

/-- Selection exchanges the pivot columns and leaves every pivot value fixed. -/
theorem column_select_factors (F : LowerBruhatForm (m := m) (K := K) A)
    (ν : AddValuation K (WithTop Γ))
    (ψ : Γ →+ V) (i : Fin m)
    (h : F.perm (letterRight (n := m + 1) i) < F.perm (letterLeft (n := m + 1) i) ∨
      upperColumnRatio F.upper i = 0) :
    ∃ G : LowerBruhatForm (A * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i)),
      G.perm = F.perm * adjSwap (n := m + 1) i ∧
      G.lower.val = F.lower.val * shear (F.perm (letterLeft (n := m + 1) i))
        (F.perm (letterRight (n := m + 1) i)) (upperColumnRatio F.upper i) ∧
      F.upper * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i) =
        simpleUpperUnit (n := m + 1) i (upperColumnRatio F.upper i) *
          permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i) * G.upper ∧
      G.pivotValues ν ψ = F.pivotValues ν ψ := by
  obtain ⟨G, hPerm, hLower, hTail, hdiag⟩ := F.column_select_data i h
  refine ⟨G, hPerm, hLower, hTail, funext fun j => ?_⟩
  unfold pivotValues
  rw [hdiag, hPerm]
  let l := letterLeft (n := m + 1) i
  let r := letterRight (n := m + 1) i
  let s := adjSwap (n := m + 1) i
  have hs (j) : s (s j) = j := Equiv.swap_apply_self l r j
  change ψ (val0 ν (F.upper.val (s (s (F.perm.symm j))) (s (s (F.perm.symm j))))) = _
  rw [hs]

/-- Selection exchanges the pivot columns and leaves every pivot value fixed. -/
theorem column_select (F : LowerBruhatForm (m := m) (K := K) A) (ν : AddValuation K (WithTop Γ))
    (ψ : Γ →+ V) (i : Fin m)
    (h : F.perm (letterRight (n := m + 1) i) < F.perm (letterLeft (n := m + 1) i) ∨
      upperColumnRatio F.upper i = 0) :
    ∃ G : LowerBruhatForm (A * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i)),
      G.perm = F.perm * adjSwap (n := m + 1) i ∧
      G.lower.val = F.lower.val * shear (F.perm (letterLeft (n := m + 1) i))
        (F.perm (letterRight (n := m + 1) i)) (upperColumnRatio F.upper i) ∧
      G.pivotValues ν ψ = F.pivotValues ν ψ := by
  obtain ⟨G, hp, hl, _, hv⟩ := F.column_select_factors ν ψ i h
  exact ⟨G, hp, hl, hv⟩

/-- Omission keeps the pivot permutation with the displayed diagonal ratios on its tail. -/
theorem column_omit_data (F : LowerBruhatForm (m := m) (K := K) A) (i : Fin m)
    (h : F.perm (letterLeft (n := m + 1) i) < F.perm (letterRight (n := m + 1) i))
    (ht : upperColumnRatio F.upper i ≠ 0) :
    let q := (upperColumnRatio F.upper i)⁻¹
    ∃ G : LowerBruhatForm (A * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i)),
      G.perm = F.perm ∧
      G.lower.val = F.lower.val * shear (F.perm (letterRight (n := m + 1) i))
        (F.perm (letterLeft (n := m + 1) i)) q ∧
      F.upper * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i) =
        simpleLowerUnit (n := m + 1) i q * G.upper ∧
      ∀ j, G.upper.val j j =
        (if j = letterLeft (n := m + 1) i then q⁻¹
          else if j = letterRight (n := m + 1) i then -q else 1) *
          F.upper.val (adjSwap (n := m + 1) i j) (adjSwap (n := m + 1) i j) := by
  intro q
  let l := letterLeft (n := m + 1) i
  let r := letterRight (n := m + 1) i
  let P := permMatrixUnit K (m + 1)
  let s := adjSwap (n := m + 1) i
  let X : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ := simpleLowerUnit (n := m + 1) i q
  let Y : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ :=
    shearMatrixUnit
    (fun e => (letterLeft_ne_letterRight (n := m + 1) i).symm (F.perm.injective e)) q
  obtain ⟨B, hB, hcol, hdiag⟩ := column_omit_upper i F.upperBorel ht
  change F.upper * P s = X * B at hcol
  have hY : IsLowerUni Y.val := isLowerUni_shear h q
  have he : A * P s = F.lower * Y * P F.perm * B := calc
    _ = F.lower * P F.perm * (F.upper * P s) := by
      simpa only [mul_assoc] using congrArg (· * P s) F.factor_eq
    _ = F.lower * (P F.perm * X) * B := by rw [hcol]; simp only [mul_assoc]
    _ = _ := by
      rw [show P F.perm * X = Y * P F.perm from
        pushColumnShear F.perm (letterLeft_ne_letterRight (n := m + 1) i).symm q]
      simp only [mul_assoc]
  let G : LowerBruhatForm (A * P s) :=
    ⟨F.lower * Y, F.perm, B, F.lowerUni.mul hY, hB, he⟩
  exact ⟨G, rfl, rfl, hcol, hdiag⟩

/-- Omission leaves the pivot permutation fixed and applies the reflected update to the two
pivot values. -/
theorem column_omit_factors (F : LowerBruhatForm (m := m) (K := K) A)
    (ν : AddValuation K (WithTop Γ))
    (ψ : Γ →+ V) (i : Fin m)
    (h : F.perm (letterLeft (n := m + 1) i) < F.perm (letterRight (n := m + 1) i))
    (ht : upperColumnRatio F.upper i ≠ 0) :
    let q := (upperColumnRatio F.upper i)⁻¹
    ∃ G : LowerBruhatForm (A * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i)),
      G.perm = F.perm ∧
      G.lower.val = F.lower.val * shear (F.perm (letterRight (n := m + 1) i))
        (F.perm (letterLeft (n := m + 1) i)) q ∧
      F.upper * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i) =
        simpleLowerUnit (n := m + 1) i q * G.upper ∧
      ∃ (η : V) (e : PivotExchange (F.pivotValues ν ψ) (G.pivotValues ν ψ) (ψ (val0 ν q)) η),
        e.left = F.perm (letterLeft (n := m + 1) i) ∧
        e.right = F.perm (letterRight (n := m + 1) i) := by
  intro q
  let l := letterLeft (n := m + 1) i
  let r := letterRight (n := m + 1) i
  let s := adjSwap (n := m + 1) i
  obtain ⟨G, hPerm, hLower, hTail, hdiag⟩ := F.column_omit_data i h ht
  let a := F.pivotValues ν ψ
  let b := G.pivotValues ν ψ
  let ξ := ψ (val0 ν q)
  let η := a (F.perm l) - a (F.perm r) + ξ
  have hq : q ≠ 0 := inv_ne_zero ht
  have hL : s l = r := Equiv.swap_apply_left l r
  have hR : s r = l := Equiv.swap_apply_right l r
  have hl : b (F.perm l) = a (F.perm r) - ξ := by
    simp only [b, a, pivotValues, hPerm, Equiv.symm_apply_apply]
    rw [hdiag, ite_eq_left rfl, hL, val0_mul ν (inv_ne_zero hq) (F.upperBorel.2 r).ne_zero,
      val0_inv ν hq, map_add, map_neg, neg_add_eq_sub]
  have hr : b (F.perm r) = a (F.perm l) + ξ := by
    simp only [b, a, pivotValues, hPerm, Equiv.symm_apply_apply]
    rw [hdiag, ite_eq_right (letterLeft_ne_letterRight (n := m + 1) i).symm, ite_eq_left rfl, hR,
      val0_mul ν (neg_ne_zero.mpr hq) (F.upperBorel.2 l).ne_zero, val0_neg, map_add, add_comm]
  refine ⟨G, hPerm, hLower, hTail, η, ⟨F.perm l, F.perm r,
    F.perm.injective.ne (letterLeft_ne_letterRight (n := m + 1) i), hl, hr, ?_, ?_, ?_⟩, rfl, rfl⟩
  · change b (F.perm l) = a (F.perm l) - η
    rw [hl]
    dsimp only [η]
    abel
  · change b (F.perm r) = a (F.perm r) + η
    rw [hr]
    dsimp only [η]
    abel
  · intro j hjl hjr
    have hneL : F.perm.symm j ≠ letterLeft (n := m + 1) i :=
      fun h => hjl (by
        change j = F.perm (letterLeft (n := m + 1) i)
        rw [← h, Equiv.apply_symm_apply])
    have hneR : F.perm.symm j ≠ letterRight (n := m + 1) i :=
      fun h => hjr (by
        change j = F.perm (letterRight (n := m + 1) i)
        rw [← h, Equiv.apply_symm_apply])
    simp only [pivotValues, hPerm, hdiag, ite_eq_right hneL, ite_eq_right hneR,
      adjSwap_apply_of_ne (n := m + 1) i hneL hneR, one_mul]

/-- Omission leaves the pivot permutation fixed and applies the reflected update to the two
pivot values. -/
theorem column_omit (F : LowerBruhatForm (m := m) (K := K) A) (ν : AddValuation K (WithTop Γ))
    (ψ : Γ →+ V) (i : Fin m)
    (h : F.perm (letterLeft (n := m + 1) i) < F.perm (letterRight (n := m + 1) i))
    (ht : upperColumnRatio F.upper i ≠ 0) :
    let q := (upperColumnRatio F.upper i)⁻¹
    ∃ G : LowerBruhatForm (A * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i)),
      G.perm = F.perm ∧
      G.lower.val = F.lower.val * shear (F.perm (letterRight (n := m + 1) i))
        (F.perm (letterLeft (n := m + 1) i)) q ∧
      ∃ (η : V) (e : PivotExchange (F.pivotValues ν ψ) (G.pivotValues ν ψ) (ψ (val0 ν q)) η),
        e.left = F.perm (letterLeft (n := m + 1) i) ∧
        e.right = F.perm (letterRight (n := m + 1) i) := by
  obtain ⟨G, hp, hl, _, η, e, heL, heR⟩ := F.column_omit_factors ν ψ i h ht
  exact ⟨G, hp, hl, η, e, heL, heR⟩

end LowerBruhatForm
end Counting
