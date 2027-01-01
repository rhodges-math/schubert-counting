module

public import SchubertCounting.Paper.CountingSpanUpperCompat
public import SchubertCounting.Paper.CountingSpanPermTranslate
public import SchubertCounting.Paper.CountingGenericDeodharCover

/-! # Compatibility of lifts in the triangular orders

Along a reduced permutation word, positivity of an upper support at the two ends forces
positivity at every preceding stage. This extends the adjacent compatibility to any
permutation whose conjugate of the upper factor is upper.
-/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K : Type*} [DivisionRing K]

/-- In a left ascent, the conjugated support stays upper after removing the preceding swap. -/
theorem inUpperBorel_drop_adjSwap (i : Fin (n - 1)) (τ : Equiv.Perm (Fin n))
    (hτ : τ.symm (letterLeft i) < τ.symm (letterRight i)) {B : Matrix (Fin n) (Fin n) K}
    (hB : InUpperBorel B)
    (hC : InUpperBorel (permBlock (adjSwap i * τ) * B * permBlock ((adjSwap i * τ)⁻¹))) :
    InUpperBorel (permBlock τ * B * permBlock τ⁻¹) := by
  let P : Matrix (Fin n) (Fin n) K := permBlock (adjSwap i)
  let C : Matrix (Fin n) (Fin n) K := permBlock (adjSwap i * τ) * B *
    permBlock ((adjSwap i * τ)⁻¹)
  have hInv : (adjSwap i)⁻¹ = adjSwap i := Equiv.symm_swap _ _
  have hR : ((adjSwap i * τ)⁻¹) (letterLeft i) = τ.symm (letterRight i) := by
    rw [_root_.mul_inv_rev, Equiv.Perm.mul_apply, hInv]
    change τ.symm (Equiv.swap (letterLeft i) (letterRight i) (letterLeft i)) = _
    rw [Equiv.swap_apply_left]
  have hL : ((adjSwap i * τ)⁻¹) (letterRight i) = τ.symm (letterLeft i) := by
    rw [_root_.mul_inv_rev, Equiv.Perm.mul_apply, hInv]
    change τ.symm (Equiv.swap (letterLeft i) (letterRight i) (letterRight i)) = _
    rw [Equiv.swap_apply_right]
  have hz : C (letterLeft i) (letterRight i) = 0 := by
    dsimp only [C]
    rw [permBlock_mul_mul_permBlock_apply]
    change B (((adjSwap i * τ)⁻¹) (letterLeft i)) (((adjSwap i * τ)⁻¹) (letterRight i)) = 0
    rw [hR, hL]
    exact hB.1 _ _ hτ
  have hP : P * P = 1 := permBlock_adjSwap_mul_self i
  have hC' : C = (P * permBlock τ) * B * (permBlock τ⁻¹ * P) := by
    simp only [C, P, _root_.mul_inv_rev, hInv, permBlock_mul]
  have he : P * C * P = permBlock τ * B * permBlock τ⁻¹ := by
    calc
      P * C * P = (P * P) * (permBlock τ * B * permBlock τ⁻¹) * (P * P) := by
        rw [hC']
        simp only [Matrix.mul_assoc]
      _ = _ := by simp [hP]
  exact he ▸ inUpperBorel_conj_adjSwap i hC hz

variable {Γ V : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup V] [Module ℚ V]

/-- The lift of a reduced permutation word conjugates every retained upper factor. -/
theorem rowPermutationLift_mul_upper_word (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {m : ℕ} {word : List (Fin m)} (hw : LeftAscents (n := m + 1) word)
    {B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ} (hB : InUpperBorel B.val)
    (hC : InUpperBorel ((permMatrixUnit K (m + 1) (wordPerm word) * B *
      (permMatrixUnit K (m + 1) (wordPerm word))⁻¹).val)) :
    rowPermutationLift ν ψ m (wordPerm word) * rowUpperLift ν ψ B =
      rowUpperLift ν ψ (permMatrixUnit K (m + 1) (wordPerm word) * B *
        (permMatrixUnit K (m + 1) (wordPerm word))⁻¹) *
        rowPermutationLift ν ψ m (wordPerm word) := by
  induction word with
  | nil => simp [wordPerm]
  | cons i word ih =>
    obtain ⟨hτ, htail⟩ := hw
    let P := permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i)
    let Q := permMatrixUnit K (m + 1) (wordPerm (n := m + 1) word)
    let H := Q * B * Q⁻¹
    let E := (P * Q) * B * (P * Q)⁻¹
    rw [wordPerm_cons] at hC ⊢
    have hH : InUpperBorel H.val :=
      inUpperBorel_drop_adjSwap (n := m + 1) i (wordPerm (n := m + 1) word) hτ hB hC
    have hE : InUpperBorel E.val := by
      simpa only [map_mul] using hC
    have hPH : P * H = E * P := by
      simp [H, E, _root_.mul_inv_rev, mul_assoc]
    have hIH := ih htail hH
    have hadj := rowSwapPerm_mul_upper (n := m + 1) ν ψ i hH hE hPH
    rw [map_mul, rowPermutationLift_adjSwap, mul_assoc, hIH, ← mul_assoc, hadj, mul_assoc,
      map_mul]

/-- Conjugating upper lifts by permutation lifts is compatible on intersecting triangular orders. -/
theorem rowPermutationLift_mul_upper (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    {B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ} (hB : InUpperBorel B.val)
    (hC : InUpperBorel ((permMatrixUnit K (m + 1) σ * B * (permMatrixUnit K (m + 1) σ)⁻¹).val)) :
    rowPermutationLift ν ψ m σ * rowUpperLift ν ψ B =
      rowUpperLift ν ψ (permMatrixUnit K (m + 1) σ * B * (permMatrixUnit K (m + 1) σ)⁻¹) *
        rowPermutationLift ν ψ m σ := by
  have h := rowPermutationLift_mul_upper_word ν ψ
    (leftAscents_of_isReduced (isReduced_insertionWord σ)) hB
    (by simpa only [wordPerm_insertionWord] using hC)
  simpa only [wordPerm_insertionWord] using h

end Counting
