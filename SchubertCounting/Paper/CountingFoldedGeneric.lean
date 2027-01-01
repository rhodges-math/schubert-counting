module

public import SchubertCounting.Paper.CountingFoldedWrapPencil
public import SchubertCounting.Paper.CountingFoldedSemilinear
public import SchubertCounting.Paper.CountingRankIncreaseCycle

/-! # Fullness of the affine wrap before specialization -/

@[expose] public section

namespace Counting

open Matrix SkewFields
open scoped Function

variable {K L D : Type*} [Field K] [Field L] [Algebra K L]
variable [DivisionRing D] [Algebra L D] {a b l m s e : ℕ}

/-- The constant part of the wrapped tensor pencil. -/
def foldedWrapLower (σ : L ≃ₐ[K] L) (c : Fin l → Fin (m + 1) → L)
    (A : Fin l → Matrix (Fin a) (Fin a) D) : Matrix (Fin a × Fin (m + 1)) (Fin a × Fin (m + 1)) D :=
  tensMat A fun i => cycVlow σ (c i)

/-- The coefficient of the wrap variable in the tensor pencil. -/
def foldedWrapUpper (σ : L ≃ₐ[K] L) (c : Fin l → Fin (m + 1) → L)
    (A : Fin l → Matrix (Fin a) (Fin a) D) : Matrix (Fin a × Fin (m + 1)) (Fin a × Fin (m + 1)) D :=
  tensMat A fun i => cycVup σ (c i)

/-- The cyclic pencil over the Laurent division ring agrees with the affine indeterminate. -/
theorem foldedWrap_affZ (σ : L ≃ₐ[K] L) (c : Fin l → Fin (m + 1) → L)
    (A : Fin l → Matrix (Fin a) (Fin a) D) :
    foldedWrapPencil σ c ((MNSeries.C : D →+* Laur D).comp (algebraMap L D))
      (fun i => (A i).map MNSeries.C) (piPow 1) =
      affZ (foldedWrapLower σ c A) (foldedWrapUpper σ c A) := by
  rw [foldedWrapPencil_affine _ _ _ _ _ (piPow_comm 1),
    foldedWrapLower, foldedWrapUpper, ← foldedBlocks_eq_tensMat, ← foldedBlocks_eq_tensMat,
    affZ, foldedBlocks_map, foldedBlocks_map]
  rfl

/-- The rank at wrap one rules out a nonzero multiple-of-cycle nullity at the indeterminate. -/
theorem foldedWrap_generic (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1)
    (c : Fin l → Fin (m + 1) → L) (A : Fin l → Matrix (Fin a) (Fin a) D)
    (ρ : D →+* D) (hρ : (ρ^[m + 1]) = id)
    (hφ : ∀ x, ρ (algebraMap L D x) = algebraMap L D (σ x))
    (hA : ∀ f p q, ρ (A f p q) = A f p q)
    (ha : a ≤ s) (hgap : m + 1 = b + e) (hBig : s * e < m + 1)
    (hEval : a * b ≤ rightRank (tensMat A fun i => cycV1 σ (c i))) :
    IsUnit (affZ (foldedWrapLower σ c A) (foldedWrapUpper σ c A)) := by
  let B := affZ (foldedWrapLower σ c A) (foldedWrapUpper σ c A)
  have hOne : a * b ≤ rightRank (foldedWrapLower σ c A + (1 : L) • foldedWrapUpper σ c A) := by
    rw [foldedWrapLower, foldedWrapUpper, ← tensMat_add_smul]
    simpa only [one_smul, cycVlow_add_cycVup] using hEval
  have hRank : a * b ≤ rightRank B := le_rank_affZ _ _ (1 : L) hOne
  have hSize := rightRank_add_rightNullity B
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hSize
  have hWidth : a * (m + 1) = a * b + a * e := by rw [hgap, Nat.mul_add]
  have hLe := Nat.mul_le_mul_right e ha
  have hNull : rightNullity B < m + 1 := by omega
  let φ := (MNSeries.C : D →+* Laur D).comp (algebraMap L D)
  let A' := fun i => (A i).map (MNSeries.C : D →+* Laur D)
  let π : Laur D := piPow 1
  let J := foldedRepeatHom (a := a) (foldedShift (m := m) π)
  have hForm : foldedWrapPencil σ c φ A' π = B := foldedWrap_affZ σ c A
  have hLift (x : L) : mapL ρ (φ x) = φ (σ x) := by
    change mapL ρ (MNSeries.C (algebraMap L D x)) = MNSeries.C (algebraMap L D (σ x))
    rw [mapL_C, hφ]
  have hFix (f : Fin l) (p q : Fin a) : mapL ρ (A' f p q) = A' f p q := by
    change mapL ρ (MNSeries.C (A f p q)) = MNSeries.C (A f p q)
    rw [mapL_C, hA]
  have hπ : mapL ρ π = π := mapL_piPow 1
  have hZ (x : Laur D) : Commute (mapL ρ π) x := hπ.symm ▸ piPow_comm 1 x
  have hCov := foldedWrapPencil_covariance σ hσ c φ A' (mapL ρ) hLift hFix π hZ
  rw [hπ, hForm] at hCov
  have hJ : J.map (mapL ρ) = J := by
    dsimp only [J]
    rw [foldedRepeat_map, foldedShift_map, hπ]
  have hJh : J ^ (m + 1) = diagonal fun _ => piPow 1 := by
    dsimp only [J]
    rw [← map_pow, foldedShift_pow_cycle]
    exact foldedRepeat_scalar π
  exact foldedWrap_full_of_rank_gap ρ B J (m + 1) hNull hρ hJ hJh hCov

end Counting
