module

public import SchubertCounting.Paper.CountingDivisionRingDetOrder
public import SchubertCounting.Paper.CountingTriangleLatticeAntiTranspose
public import Mathlib.Data.Finset.Sort

/-! # Determinant orders of Gaussian pivot-prefix minors -/

@[expose] public section

namespace Counting

open Matrix

variable {D Γ : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

/-- An upper Borel matrix has determinant order the sum of the valuations of its diagonal. -/
theorem divisionRingDetOrder_upper_diag {k : ℕ} (ν : AddValuation D (WithTop Γ))
    {A : Matrix (Fin k) (Fin k) D} (hA : InUpperBorel A) :
    divisionRingDetOrder ν A = ↑(∑ i, val0 ν (A i i)) := by
  cases k with
  | zero => simp only [divisionRingDetOrder_empty, Finset.univ_eq_empty, Finset.sum_empty,
      WithTop.coe_zero]
  | succ k =>
    obtain ⟨C, _, hCA, hAC⟩ := hA.exists_inv
    let T : (Matrix (Fin (k + 1)) (Fin (k + 1)) D)ˣ := ⟨A, C, hAC, hCA⟩
    change divisionRingDetOrder ν T.val = _
    rw [divisionRingDetOrder_eq_pivotSum ν T 1, divisionRingPivotSum_upper_diag ν T hA.1]

/-- A lower unitriangular matrix has determinant order zero. -/
theorem divisionRingDetOrder_lowerUni {k : ℕ} (ν : AddValuation D (WithTop Γ))
    {A : Matrix (Fin k) (Fin k) D} (hA : IsLowerUni A) : divisionRingDetOrder ν A = 0 := by
  cases k with
  | zero => exact divisionRingDetOrder_empty ν A
  | succ k =>
    obtain ⟨C, _, hCA, hAC⟩ := hA.exists_lowerUni_inv
    let T : (Matrix (Fin (k + 1)) (Fin (k + 1)) D)ˣ := ⟨A, C, hAC, hCA⟩
    let F : LowerBruhatForm T := ⟨T, 1, 1, hA, inUpperBorel_one, by simp only [map_one, mul_one]⟩
    change divisionRingDetOrder ν T.val = 0
    rw [divisionRingDetOrder_eq_pivotSum ν T 1, divisionRingPivotSum, F.gaussianValues_one]
    simp only [LowerBruhatForm.pivotValues, F, Units.val_one, Matrix.one_apply_eq,
        val0_one, map_zero,
      Finset.sum_const_zero, WithTop.coe_zero]

/-- A permutation matrix has determinant order zero. -/
theorem divisionRingDetOrder_perm {k : ℕ} (ν : AddValuation D (WithTop Γ))
    (π : Equiv.Perm (Fin k)) :
    divisionRingDetOrder ν (permBlock π : Matrix (Fin k) (Fin k) D) = 0 := by
  cases k with
  | zero => exact divisionRingDetOrder_empty ν _
  | succ k =>
    change divisionRingDetOrder ν (permMatrixUnit D (k + 1) π).val = 0
    have h := divisionRingPivotSum_perm_mul ν 1 π
    rw [mul_one, divisionRingPivotSum_one] at h
    rw [divisionRingDetOrder_eq_pivotSum ν _ 1, h, WithTop.coe_zero]

private theorem lower_prefix_mul {k n : ℕ} (hk : k ≤ n)
    (L A : Matrix (Fin n) (Fin n) D) (hL : ∀ i j, i < j → L i j = 0)
    (c : Fin k → Fin n) :
    (L * A).submatrix (Fin.castLE hk) c =
      L.submatrix (Fin.castLE hk) (Fin.castLE hk) * A.submatrix (Fin.castLE hk) c := by
  classical
  let R := Fin.castLE hk
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  let g (a : Fin n) := L (R i) a * A a (c j)
  change ∑ a, g a = ∑ a, g (R a)
  have hInj : Function.Injective R := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  have hImage : ∑ a ∈ Finset.univ.image R, g a = ∑ a : Fin k, g (R a) :=
    Finset.sum_image (fun _ _ _ _ h => hInj h)
  rw [← hImage]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro a _ ha
  have hka : k ≤ a.val := Nat.le_of_not_lt (fun h => ha (Finset.mem_image.mpr
    ⟨⟨a.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩))
  have hi : R i < a := i.isLt.trans_le hka
  simp only [g, hL _ _ hi, zero_mul]

namespace LowerBruhatForm

variable {k m : ℕ} {A : (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ}

/-- For a prefix of rows, the submatrix on their pivot columns has determinant
order equal to the sum of their pivot values. The chosen columns are in increasing order. -/
theorem prefix_pivotMinor_order (F : LowerBruhatForm A) (ν : AddValuation D (WithTop Γ))
    (hk : k ≤ m + 1) (cols : Fin k ↪o Fin (m + 1)) (σ : Equiv.Perm (Fin k))
    (hcols : ∀ j, F.perm (cols j) = Fin.castLE hk (σ j)) :
    divisionRingDetOrder ν (A.val.submatrix (Fin.castLE hk) cols) =
      ↑(∑ j : Fin k, F.pivotValues ν (AddMonoidHom.id Γ) (Fin.castLE hk j)) := by
  let R := Fin.castLE hk
  let L := F.lower.val.submatrix R R
  let B := F.upper.val.submatrix cols cols
  have hL : IsLowerUni L :=
    ⟨fun i j h => F.lowerUni.1 _ _ h, fun j => F.lowerUni.2 (R j)⟩
  have hB : InUpperBorel B :=
    ⟨fun i j h => F.upperBorel.1 _ _ (cols.strictMono h), fun j => F.upperBorel.2 (cols j)⟩
  have hMid : (permBlock F.perm * F.upper.val).submatrix R cols = permBlock σ * B := by
    ext i j
    simp only [Matrix.submatrix_apply, permBlock_mul_apply]
    have hc : F.perm.symm (R i) = cols (σ.symm i) := by
      rw [← Equiv.symm_apply_apply F.perm (cols (σ.symm i)), hcols, Equiv.apply_symm_apply]
    rw [hc]
    rfl
  have hA : A.val = (F.lower.val * permBlock F.perm) * F.upper.val :=
    congrArg (fun X => X.val) F.factor_eq
  have hProduct : A.val.submatrix R cols = L * (permBlock σ * B) := by
    rw [hA, Matrix.mul_assoc, lower_prefix_mul hk _ _ F.lowerUni.1, hMid]
  change divisionRingDetOrder ν (A.val.submatrix R cols) = _
  rw [hProduct, divisionRingDetOrder_mul, divisionRingDetOrder_lowerUni ν hL, zero_add,
    divisionRingDetOrder_mul, divisionRingDetOrder_perm,
        divisionRingDetOrder_upper_diag ν hB, zero_add]
  apply WithTop.coe_inj.mpr
  calc
    _ = ∑ j : Fin k, F.pivotValues ν (AddMonoidHom.id Γ) (R (σ j)) := by
      apply Finset.sum_congr rfl
      intro j _
      change val0 ν (F.upper.val (cols j) (cols j)) =
        F.pivotValues ν (AddMonoidHom.id Γ) (Fin.castLE hk (σ j))
      rw [← hcols j, pivotValues, Equiv.symm_apply_apply, AddMonoidHom.id_apply]
    _ = _ := Equiv.sum_comp σ (fun j => F.pivotValues ν (AddMonoidHom.id Γ) (R j))

/-- The increasing enumeration of the pivot columns supplies the square minor for
every prefix, including the empty prefix. -/
theorem exists_prefix_pivotMinor_order (F : LowerBruhatForm A) (ν : AddValuation D (WithTop Γ))
    (hk : k ≤ m + 1) :
    ∃ cols : Fin k ↪o Fin (m + 1), divisionRingDetOrder ν (A.val.submatrix (Fin.castLE hk) cols) =
      ↑(∑ j : Fin k, F.pivotValues ν (AddMonoidHom.id Γ) (Fin.castLE hk j)) := by
  classical
  let R := Fin.castLE hk
  let s := Finset.univ.image (F.perm.symm ∘ R)
  have hInj : Function.Injective R := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) h)
  have hs : s.card = k := by
    simp only [s, Finset.card_image_of_injective _ (F.perm.symm.injective.comp hInj),
      Finset.card_univ, Fintype.card_fin]
  let cols := s.orderEmbOfFin hs
  have hc (j : Fin k) : ∃ i : Fin k, F.perm (cols j) = R i := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem hs j)
    exact ⟨i, by rw [← hi, Function.comp_apply, Equiv.apply_symm_apply]⟩
  choose q hq using hc
  have hqInj : Function.Injective q := by
    intro a b h
    apply cols.injective
    apply F.perm.injective
    rw [hq a, hq b, h]
  let σ := Equiv.ofBijective q (Finite.injective_iff_bijective.mp hqInj)
  exact ⟨cols, F.prefix_pivotMinor_order ν hk cols σ hq⟩

end LowerBruhatForm

end Counting
