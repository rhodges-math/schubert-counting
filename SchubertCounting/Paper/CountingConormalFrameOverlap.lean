module

public import SchubertCounting.Paper.CountingConormalChartIdeal
public import SchubertCounting.Paper.CountingDeodharRichardsonFrames

/-! # Conormal equations are invariant under a change of pivot frame -/

@[expose] public section

namespace Counting

open FlagVarieties Matrix
open scoped Matrix

noncomputable section

universe u v
variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n)

private theorem upper_mul_strictUpper {B C : Mat R}
    (hB : IsUpper B) (hC : ∀ i j : Fin n, j ≤ i → C i j = 0) :
    ∀ i j : Fin n, j ≤ i → (B * C) i j = 0 := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases lt_or_ge k i with hk | hk
  · rw [hB i k hk, zero_mul]
  · rw [hC k j (hij.trans hk), mul_zero]

private theorem strictUpper_mul_upper {B C : Mat R}
    (hB : ∀ i j : Fin n, j ≤ i → B i j = 0) (hC : IsUpper C) :
    ∀ i j : Fin n, j ≤ i → (B * C) i j = 0 := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases lt_or_ge j k with hk | hk
  · rw [hC k j hk, mul_zero]
  · rw [hB i k (hk.trans hij), zero_mul]

/-- The conormal equations are preserved under a change of upper Borel frame
representing the same cotangent endomorphism. -/
theorem frameConormal_of_upper_change {G H ξ η : ι → Mat R}
    (hG : ∀ a, IsUnit (G a).det)
    (hFr : ∀ a, ∃ B : Mat R, InUpperBorel B ∧ H a = G a * B)
    (hC : ∀ a, G a * (ξ a)ᵀ = H a * (η a)ᵀ) (h : FrameConormal G ξ) :
    FrameConormal H η := by
  refine ⟨?_, ?_, ?_⟩
  · intro a i j hij
    obtain ⟨B, hB, hEq⟩ := hFr a
    obtain ⟨B', hB', hB'B, -⟩ := hB.exists_inv
    have he : G a * (B * (η a)ᵀ) = G a * (ξ a)ᵀ := by
      rw [← Matrix.mul_assoc, ← hEq, ← hC]
    have he' : B * (η a)ᵀ = (ξ a)ᵀ := by
      have hh := congrArg (fun K => (G a)⁻¹ * K) he
      simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ (hG a)] using hh
    have hη : (η a)ᵀ = B' * (ξ a)ᵀ := by
      rw [← he', ← Matrix.mul_assoc, hB'B, Matrix.one_mul]
    rw [hη, hEq, Matrix.mul_assoc B', ← Matrix.mul_assoc (ξ a)ᵀ]
    exact upper_mul_strictUpper hB'.1 (strictUpper_mul_upper (h.lowering a) hB.1) i j hij
  · simpa only [hC] using h.balanced
  · intro w hw
    simpa only [hC] using h.products w hw

/-- The conormal equations depend only on the flags and the endomorphisms they carry,
over arbitrary commutative coefficient rings. -/
theorem frameConormal_iff_of_flag_eq {G H ξ η : ι → Mat R}
    (hG : ∀ a, IsUnit (G a).det) (hH : ∀ a, IsUnit (H a).det)
    (hFr : ∀ a, matrixFlag (G a) (hG a) = matrixFlag (H a) (hH a))
    (hC : ∀ a, G a * (ξ a)ᵀ = H a * (η a)ᵀ) :
    FrameConormal G ξ ↔ FrameConormal H η :=
  ⟨frameConormal_of_upper_change hG
    (fun a => upperBorel_change_of_matrixFlag_eq (hG a) (hH a) (hFr a)) hC,
    frameConormal_of_upper_change hH
      (fun a => upperBorel_change_of_matrixFlag_eq (hH a) (hG a) (hFr a).symm)
      (fun a => (hC a).symm)⟩

end

end Counting
