module

public import SchubertCounting.Paper.CountingTriangleLatticeColumnBlocks
public import SchubertCounting.Paper.CountingTriangleLatticeAntiTranspose
public import SchubertCounting.Paper.CountingTriangleLatticeCompatibility

/-! # Pivots of triangular matrices and the column exchange lemma

This file proves (4.11), that upper unitriangular and permutation matrices have zero pivot
valuations in every row order, together with the more general fact that an invertible upper
triangular matrix has its diagonal valuations as pivots in every row order. It then states
Lemma 4.23 with the two ratios `t₋ = B_{j+1,j+1} B_{j,j+1}⁻¹` and
`t₊ = B_{j,j+1} B_{j+1,j+1}⁻¹`, the explicit factorizations of `A P_{s_j}`, and the Bruhat
normal form of the result. Indices are zero-based: the letter `j` exchanges `j` and `j + 1`.
-/

@[expose] public section

namespace Counting

open Matrix

variable {m : ℕ} {D Γ V : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ

/-- The upper triangular matrices with unit diagonal give a Bruhat normal form of
`P_π⁻¹ B` with trivial lower factor and pivot permutation `π⁻¹`. -/
private def upperRowOrderForm {B : U} (hB : InUpperBorel B.val) (π : Equiv.Perm (Fin (m + 1))) :
    LowerBruhatForm ((permMatrixUnit D (m + 1) π)⁻¹ * B) :=
  ⟨1, π⁻¹, B, isLowerUni_one, hB, by rw [map_inv, one_mul]⟩

/-- An invertible upper triangular matrix has its diagonal valuations as pivot valuations in
every row order, recorded at the original row labels. -/
theorem divisionRingOrderedPivotValues_upper (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    {B : U} (hB : InUpperBorel B.val) (π : Equiv.Perm (Fin (m + 1))) :
    divisionRingOrderedPivotValues ν ψ B π = fun i => ψ (val0 ν (B.val i i)) := by
  rw [divisionRingOrderedPivotValues_eq ν ψ B π (upperRowOrderForm hB π)]
  funext i
  simp only [Function.comp_apply, LowerBruhatForm.pivotValues, upperRowOrderForm,
    Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- The pivot valuations of an upper unitriangular matrix vanish in every row order. -/
theorem divisionRingOrderedPivotValues_upperUni (ν : AddValuation D (WithTop Γ))
    (ψ : Γ →+ V) {N : U} (hN : IsUpperUni N.val) (π : Equiv.Perm (Fin (m + 1))) :
    divisionRingOrderedPivotValues ν ψ N π = 0 := by
  rw [divisionRingOrderedPivotValues_upper ν ψ hN.inUpperBorel π]
  funext i
  rw [hN.2 i, val0_one, map_zero, Pi.zero_apply]

/-- The pivot valuations of a permutation matrix vanish in every row order: its pivots
are its entries equal to one. -/
theorem divisionRingOrderedPivotValues_perm (ν : AddValuation D (WithTop Γ))
    (ψ : Γ →+ V) (σ π : Equiv.Perm (Fin (m + 1))) :
    divisionRingOrderedPivotValues ν ψ (permMatrixUnit D (m + 1) σ) π = 0 := by
  let F : LowerBruhatForm ((permMatrixUnit D (m + 1) π)⁻¹ * permMatrixUnit D (m + 1) σ) :=
    ⟨1, π⁻¹ * σ, 1, isLowerUni_one, inUpperBorel_one, by rw [map_mul, map_inv, one_mul,
      mul_one]⟩
  rw [divisionRingOrderedPivotValues_eq ν ψ _ π F]
  funext i
  simp only [Function.comp_apply, LowerBruhatForm.pivotValues, F, Units.val_one,
    Matrix.one_apply_eq, val0_one, map_zero, Pi.zero_apply]

/-- **(4.11).** For every upper unitriangular `N` and all `π, σ`, the pivot vectors
`d_π(N)` and `d_π(P_σ)` vanish. -/
theorem zero_pivot_valuations (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    {N : U} (hN : IsUpperUni N.val) (π σ : Equiv.Perm (Fin (m + 1))) :
    divisionRingOrderedPivotValues ν ψ N π = 0 ∧
      divisionRingOrderedPivotValues ν ψ (permMatrixUnit D (m + 1) σ) π = 0 :=
  ⟨divisionRingOrderedPivotValues_upperUni ν ψ hN π,
    divisionRingOrderedPivotValues_perm ν ψ σ π⟩

namespace LowerBruhatForm

/-- **Lemma 4.23 (i).** Let `A = L P_ρ B` be in Bruhat normal form, `ρ(j) < ρ(j + 1)` and
`B_{j,j+1} ≠ 0`, and put `t₋ = B_{j+1,j+1} B_{j,j+1}⁻¹`. Exchanging columns `j, j + 1`
changes the pair of pivot valuations in positions `ρ(j), ρ(j + 1)` of `d_id(A)` by
`R_{ν(t₋)}` and fixes all others. Moreover `A P_{s_j} = L P_ρ y_j(t₋) B'
= L (I + t₋ E_{ρ(j+1),ρ(j)}) P_ρ B'`, where the last factorization `G` is in Bruhat normal
form with invertible upper triangular factor `B'`. -/
theorem column_exchange_omission {A : U} (F : LowerBruhatForm A) (ν : AddValuation D (WithTop Γ))
    (ψ : Γ →+ V) (j : Fin m)
    (hρ : F.perm (letterLeft (n := m + 1) j) < F.perm (letterRight (n := m + 1) j))
    (hB : F.upper.val (letterLeft (n := m + 1) j) (letterRight (n := m + 1) j) ≠ 0) :
    let l := letterLeft (n := m + 1) j
    let r := letterRight (n := m + 1) j
    let tm := F.upper.val r r * (F.upper.val l r)⁻¹
    let a := divisionRingOrderedPivotValues ν ψ A 1
    let b := divisionRingOrderedPivotValues ν ψ
      (A * permMatrixUnit D (m + 1) (adjSwap (n := m + 1) j)) 1
    (b (F.perm l), b (F.perm r)) = pivotReflect (ψ (val0 ν tm)) (a (F.perm l), a (F.perm r)) ∧
      (∀ k, k ≠ F.perm l → k ≠ F.perm r → b k = a k) ∧
      ∃ G : LowerBruhatForm (A * permMatrixUnit D (m + 1) (adjSwap (n := m + 1) j)),
        G.perm = F.perm ∧ G.lower.val = F.lower.val * shear (F.perm r) (F.perm l) tm ∧
        A.val * permBlock (adjSwap (n := m + 1) j) =
          F.lower.val * permBlock F.perm * shear r l tm * G.upper.val ∧
        A.val * permBlock (adjSwap (n := m + 1) j) =
          F.lower.val * shear (F.perm r) (F.perm l) tm * permBlock F.perm * G.upper.val := by
  intro l r tm a b
  have hr : F.upper.val r r ≠ 0 := (F.upperBorel.2 r).ne_zero
  have ht : upperColumnRatio F.upper j ≠ 0 := mul_ne_zero hB (inv_ne_zero hr)
  have hq : (upperColumnRatio F.upper j)⁻¹ = tm := inv_upperColumnRatio_eq F.upper j
  obtain ⟨G, hPerm, hLower, hTail, η, e, heL, heR⟩ := F.column_omit_factors ν ψ j hρ ht
  have hξ : ψ (val0 ν (upperColumnRatio F.upper j)⁻¹) = ψ (val0 ν tm) := by rw [hq]
  rw [hq] at hLower hTail
  have ha : a = F.pivotValues ν ψ := F.gaussianValues_one ν ψ
  have hb : b = G.pivotValues ν ψ := G.gaussianValues_one ν ψ
  have hFact : A.val * permBlock (adjSwap (n := m + 1) j) =
      F.lower.val * permBlock F.perm * shear r l tm * G.upper.val := by
    have h1 := congrArg Units.val
      (congrArg (· * permMatrixUnit D (m + 1) (adjSwap (n := m + 1) j)) F.factor_eq)
    have h2 := congrArg Units.val hTail
    simp only [Units.val_mul] at h1 h2
    change A.val * (permMatrixUnit D (m + 1) (adjSwap (n := m + 1) j)).val = _
    rw [h1, Matrix.mul_assoc _ F.upper.val, h2]
    simp only [Matrix.mul_assoc]
    rfl
  refine ⟨?_, ?_, G, hPerm, hLower, hFact, ?_⟩
  · have h1 : G.pivotValues ν ψ (F.perm l) = F.pivotValues ν ψ (F.perm r) - ψ (val0 ν tm) := by
      rw [← heL]
      refine e.left_xi.trans ?_
      rw [heR]
      exact congrArg (fun x => F.pivotValues ν ψ (F.perm r) - x) hξ
    have h2 : G.pivotValues ν ψ (F.perm r) = F.pivotValues ν ψ (F.perm l) + ψ (val0 ν tm) := by
      rw [← heR]
      refine e.right_xi.trans ?_
      rw [heL]
      exact congrArg (fun x => F.pivotValues ν ψ (F.perm l) + x) hξ
    rw [ha, hb, h1, h2]
    rfl
  · intro k hl hr'
    rw [ha, hb]
    exact e.fixed k (by rw [heL]; exact hl) (by rw [heR]; exact hr')
  · have h := congrArg Units.val G.factor_eq
    simp only [Units.val_mul] at h
    change A.val * (permMatrixUnit D (m + 1) (adjSwap (n := m + 1) j)).val = _
    rw [h, hLower, hPerm]
    rfl

/-- **Lemma 4.23 (ii).** Let `A = L P_ρ B` be in Bruhat normal form, and suppose that it is
not the case that `ρ(j) < ρ(j + 1)` and `B_{j,j+1} ≠ 0`. Put `t₊ = B_{j,j+1} B_{j+1,j+1}⁻¹`.
Then `d_id(A P_{s_j}) = d_id(A)` and `A P_{s_j} = L P_ρ x_j(t₊) P_{s_j} B'
= L (I + t₊ E_{ρ(j),ρ(j+1)}) P_{ρ s_j} B'`, where the last factorization `G` is in Bruhat
normal form with invertible upper triangular factor `B'`. -/
theorem column_exchange_selection {A : U} (F : LowerBruhatForm A)
    (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (j : Fin m)
    (h : ¬ (F.perm (letterLeft (n := m + 1) j) < F.perm (letterRight (n := m + 1) j) ∧
      F.upper.val (letterLeft (n := m + 1) j) (letterRight (n := m + 1) j) ≠ 0)) :
    let l := letterLeft (n := m + 1) j
    let r := letterRight (n := m + 1) j
    let s := adjSwap (n := m + 1) j
    let tp := F.upper.val l r * (F.upper.val r r)⁻¹
    divisionRingOrderedPivotValues ν ψ (A * permMatrixUnit D (m + 1) s) 1 =
        divisionRingOrderedPivotValues ν ψ A 1 ∧
      ∃ G : LowerBruhatForm (A * permMatrixUnit D (m + 1) s), G.perm = F.perm * s ∧
        G.lower.val = F.lower.val * shear (F.perm l) (F.perm r) tp ∧
        A.val * permBlock s =
          F.lower.val * permBlock F.perm * shear l r tp * permBlock s * G.upper.val ∧
        A.val * permBlock s =
          F.lower.val * shear (F.perm l) (F.perm r) tp * permBlock (F.perm * s) * G.upper.val := by
  intro l r s tp
  have hr : F.upper.val r r ≠ 0 := (F.upperBorel.2 r).ne_zero
  have hcase : F.perm r < F.perm l ∨ upperColumnRatio F.upper j = 0 := by
    by_cases hlt : F.perm l < F.perm r
    · right
      have hz : F.upper.val l r = 0 := by
        by_contra hne
        exact h ⟨hlt, hne⟩
      change F.upper.val l r * (F.upper.val r r)⁻¹ = 0
      rw [hz, zero_mul]
    · left
      have hne : F.perm l ≠ F.perm r :=
        F.perm.injective.ne (letterLeft_ne_letterRight (n := m + 1) j)
      exact lt_of_le_of_ne (not_lt.mp hlt) hne.symm
  obtain ⟨G, hPerm, hLower, hTail, hv⟩ := F.column_select_factors ν ψ j hcase
  have hFact : A.val * permBlock s =
      F.lower.val * permBlock F.perm * shear l r tp * permBlock s * G.upper.val := by
    have h1 := congrArg Units.val (congrArg (· * permMatrixUnit D (m + 1) s) F.factor_eq)
    have h2 := congrArg Units.val hTail
    simp only [Units.val_mul] at h1 h2
    change A.val * (permMatrixUnit D (m + 1) s).val = _
    rw [h1, Matrix.mul_assoc _ F.upper.val, h2]
    simp only [Matrix.mul_assoc]
    rfl
  refine ⟨?_, G, hPerm, hLower, hFact, ?_⟩
  · rw [G.gaussianValues_one ν ψ, F.gaussianValues_one ν ψ, hv]
  · have h' := congrArg Units.val G.factor_eq
    simp only [Units.val_mul] at h'
    change A.val * (permMatrixUnit D (m + 1) s).val = _
    rw [h', hLower, hPerm]
    rfl

end LowerBruhatForm

end Counting
