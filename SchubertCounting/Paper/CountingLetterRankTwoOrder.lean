module

public import SchubertCounting.Paper.CountingLetterRankTwoGroup
public import SchubertCounting.Paper.CountingRecoverRankOrd

/-! # Comparing the two-group order with ordinary determinants -/

@[expose] public section

namespace Counting

open Matrix SkewFields

noncomputable section

variable {k n : Type*} [Field k] [Fintype n] [DecidableEq n]

private theorem redL_detL_ne_zero {P : Matrix n n (Laur k)} (h : IsIntUnit P) :
    redL (detL P) ≠ 0 := by
  obtain ⟨hP, Q, hQ, hPQ, -⟩ := h
  let _ : CommRing (Laur k) := laurCommRing k
  have hdet : detL P * detL Q = 1 := by
    unfold detL
    rw [← Matrix.det_mul, hPQ, Matrix.det_one]
  have hred := redL_mul (isIntL_detL hP) (isIntL_detL hQ)
  rw [hdet, redL_one] at hred
  exact left_ne_zero_of_mul (hred.symm.trans_ne one_ne_zero)

/-- Over a field the Laurent order of the ordinary determinant is the determinant order. -/
theorem detOrder_eq_ordL_detL (A : Matrix n n (Laur k)) : detOrder A = ordL (detL A) := by
  by_cases h : IsUnit A
  · obtain ⟨d, hd⟩ := exists_isOrdDet h
    have hlead : coeffL (detL A) d ≠ 0 := by
      let _ : CommRing (Laur k) := laurCommRing k
      obtain ⟨P, Q, μ, hP, hQ, rfl, rfl⟩ := hd
      have hd' : detL (P * diagonal (fun i => (piPow (μ i) : Laur k)) * Q) =
          piPow (∑ i, μ i) * (detL P * detL Q) := by
        unfold detL
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, prod_piPow]
        ring
      rw [hd', coeffL_piPow_mul, sub_self]
      change redL (detL P * detL Q) ≠ 0
      rw [redL_mul (isIntL_detL hP.1) (isIntL_detL hQ.1)]
      exact mul_ne_zero (redL_detL_ne_zero hP) (redL_detL_ne_zero hQ)
    have hn : detL A ≠ 0 := fun hz => hlead (by rw [hz]; rfl)
    rw [detOrder_eq_finite hd, ordL_of_ne hn, ordZ_eq (fun j hj => coeffL_detL_lt hd hj) hlead]
  · have hz : detL A = 0 := by
      by_contra hne
      exact h (isUnit_of_detL_ne hne)
    rw [detOrder_eq_top_iff.mpr h, hz]
    simp [ordL]

/-- Divide finite orders by the tensor size, carrying infinity to infinity. -/
def normalizedDetOrder (h : ℕ) : WithTop ℤ → WithTop ℚ :=
  WithTop.map (fun d => (d : ℚ) / h)

/-- Normalizing finite orders by `h` is monotone. -/
theorem normalizedDetOrder_mono (h : ℕ) : Monotone (normalizedDetOrder h) :=
  WithTop.monotone_map_iff.mpr fun _ _ hle =>
    div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)

/-- Normalizing a scaled order by the same positive size gives the order as a rational number. -/
theorem normalizedDetOrder_scale {h : ℕ} (hh : 0 < h) (d : WithTop ℤ) :
    normalizedDetOrder h (scaleDetOrder h d) = WithTop.map (fun x : ℤ => (x : ℚ)) d := by
  simp only [normalizedDetOrder, scaleDetOrder, WithTop.map_map]
  congr 1
  funext x
  simp only [Function.comp_apply, Int.cast_mul, Int.cast_natCast]
  exact mul_div_cancel_left₀ _ (by positivity)

variable {K ι κ : Type*} [Field K] [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  [Fintype κ] [LinearOrder κ] [WellFoundedLT κ] {a b : ℕ}

private theorem mapL_fintype_sum {E S F : Type*} [DivisionRing E] [DivisionRing S] [Fintype F]
    (φ : E →+* S) (f : F → Laur E) : mapL φ (∑ j, f j) = ∑ j, mapL φ (f j) :=
  map_sum (mapL φ) f Finset.univ

omit [Fintype n] [DecidableEq n] in
/-- The generic determinant order is unchanged when extending both ground fields. -/
theorem twoGroupPencilLaur_extend (φ : k →+* K)
    (C : Option (ι ⊕ κ) → Matrix n n (Laur k)) :
    twoGroupPencilLaur (fun j => (C j).map (mapL φ)) =
      (twoGroupPencilLaur C).map (mapL (TwoGroupField.extend φ)) := by
  let E : Type _ := TwoGroupField k ι κ
  let S : Type _ := TwoGroupField K ι κ
  let α : Laur k →+* Laur E := mapL TwoGroupField.const
  let β : Laur K →+* Laur S := mapL TwoGroupField.const
  let γ : Laur E →+* Laur S := mapL (TwoGroupField.extend φ)
  have hc (x : Laur k) : β (mapL φ x) = γ (α x) :=
    laur_ext fun j => by
      simp only [β, γ, α, coeffL_mapL]
      exact (TwoGroupField.extend_const (ι := ι) (κ := κ) φ (coeffL x j)).symm
  have hl (i : ι ⊕ κ) : γ (MNSeries.C (TwoGroupField.letter i)) =
      MNSeries.C (TwoGroupField.letter i) := by
    simp only [γ, mapL_C]
    exact congrArg MNSeries.C (TwoGroupField.extend_letter φ i)
  refine Matrix.ext fun p q => ?_
  change β (mapL φ (C none p q)) + ∑ i, β (mapL φ (C (some i) p q)) *
      MNSeries.C (TwoGroupField.letter i) =
    γ (α (C none p q) + ∑ i, α (C (some i) p q) * MNSeries.C (TwoGroupField.letter i))
  have hsum (f : (ι ⊕ κ) → Laur E) : γ (∑ j, f j) = ∑ j, γ (f j) :=
    mapL_fintype_sum (TwoGroupField.extend (ι := ι) (κ := κ) φ) f
  rw [γ.map_add, hsum]
  simp only [γ.map_mul, hl, hc]

/-- Two successive central substitutions bound the order by their product size. -/
theorem twoGroupTensor_order_le (C : Option (ι ⊕ κ) → Matrix n n (Laur k))
    (X : ι → Matrix (Fin a) (Fin a) k) (Y : κ → Matrix (Fin b) (Fin b) k)
    (ha : 0 < a) (hb : 0 < b) :
    scaleDetOrder (a * b) (detOrder (twoGroupPencilLaur C)) ≤
      detOrder (twoGroupTensorLaur C X Y) := by
  have h₂ := rationalLetterTensor_order_le (RingHom.id (FreeExtension k ι))
    (secondGroupLaurCoeffs C) (fun j => (optLetter Y j).map FreeExtension.coeffIncl) hb
    (fun j p q c => FreeExtension.coeffIncl_central (optLetter Y j p q) (mul_comm _) c)
  rw [← twoGroupPencilLaur_eq_second, ← rationalLetterPencilLaur_firstGroupAt C Y] at h₂
  have h₁ := rationalLetterTensor_order_le (RingHom.id k) (firstGroupCoeffsAt C Y) (optLetter X) ha
    (fun j p q c => mul_comm (optLetter X j p q) c)
  rw [← scaleDetOrder_comp]
  exact ((scaleDetOrder_mono a) h₂).trans h₁

/-- The normalized ordinary determinant of every tensor substitution bounds the generic order. -/
theorem twoGroupTensor_normalized_ge (φ : k →+* K)
    (C : Option (ι ⊕ κ) → Matrix n n (Laur k))
    (X : ι → Matrix (Fin a) (Fin a) K) (Y : κ → Matrix (Fin b) (Fin b) K)
    (ha : 0 < a) (hb : 0 < b) :
    WithTop.map (fun x : ℤ => (x : ℚ)) (detOrder (twoGroupPencilLaur C)) ≤
      normalizedDetOrder (a * b)
        (ordL (detL (twoGroupTensorLaur (fun j => (C j).map (mapL φ)) X Y))) := by
  have h := twoGroupTensor_order_le (fun j => (C j).map (mapL φ)) X Y ha hb
  rw [twoGroupPencilLaur_extend, detOrder_mapL, detOrder_eq_ordL_detL] at h
  have h' := (normalizedDetOrder_mono (a * b)) h
  rwa [normalizedDetOrder_scale (Nat.mul_pos ha hb)] at h'

end

end Counting
