module

public import SchubertCounting.Paper.CountingSpanChartUpperOps

/-! # Multiplying lifted upper normal forms at a reduced step -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

/-- Reassociate two upper normal forms after the intervening simple root is separated. -/
private theorem chartReassociate {G : Type*} [Monoid G]
    {U D P N A E S R X C X₁ C₁ X₂ E₁ C₂ : G}
    (hNA : N * A = X * C) (hPX : P * X = X₁ * P) (hCE : C * E = E * C₁)
    (hDX : D * X₁ = X₂ * D) (hPE : P * E = E₁ * P) (hCS : C₁ * S = S * C₂) :
    (U * D * P * N) * (A * E * S * R) =
      (U * X₂) * (D * E₁) * (P * S) * (C₂ * R) := by
  calc
    _ = U * D * P * (N * A) * E * S * R := by simp only [mul_assoc]
    _ = U * D * (P * X) * (C * E) * S * R := by rw [hNA]; simp only [mul_assoc]
    _ = U * (D * X₁) * (P * E) * (C₁ * S) * R := by
      rw [hPX, hCE]
      simp only [mul_assoc]
    _ = _ := by rw [hDX, hPE, hCS]; simp only [mul_assoc]

variable {m : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- The matrix product of an upper unitriangular, diagonal, permutation and upper unitriangular
factor. -/
def chartUpperUnit (τ : Equiv.Perm (Fin (m + 1)))
    (U D N : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) :
    (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ :=
  U * D * permMatrixUnit K (m + 1) τ * N

/-- The ordered product of lifts of the four factors of an upper chart form. -/
noncomputable def chartUpperLift (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (τ : Equiv.Perm (Fin (m + 1))) (U D N : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) :
    Equiv.Perm ((Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ × (V ⊗[ℚ] V)) :=
  rowUpperLift ν ψ U * rowUpperLift ν ψ D * rowPermutationLift ν ψ m τ *
    rowUpperLift ν ψ N

/-- At an ascent, appending an upper simple-reflection form multiplies the diagonal by the
transported new diagonal. Its only lift correction is the ordered pairing of those diagonals. -/
theorem chartUpperLift_append_simple (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (τ : Equiv.Perm (Fin (m + 1))) (i : Fin m)
    (hτ : τ (letterLeft (n := m + 1) i) < τ (letterRight (n := m + 1) i))
    {U D N A E R : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (hU : IsUpperUni U.val) (hD : IsDiagUnit D.val) (hN : IsUpperUni N.val)
    (hA : IsUpperUni A.val) (hE : IsDiagUnit E.val) (hR : IsUpperUni R.val) :
    let P := permMatrixUnit K (m + 1) τ
    let E₁ := P * E * P⁻¹
    let s := adjSwap (n := m + 1) i
    ∃ U' N', IsUpperUni U'.val ∧ IsUpperUni N'.val ∧
      chartUpperUnit τ U D N * chartUpperUnit s A E R =
        chartUpperUnit (τ * s) U' (D * E₁) N' ∧
      chartUpperLift ν ψ τ U D N * chartUpperLift ν ψ s A E R =
        rowTensorTranslation (rowDiagTensor ν ψ D.val E₁.val) *
          chartUpperLift ν ψ (τ * s) U' (D * E₁) N' := by
  intro P E₁ s
  let S := permMatrixUnit K (m + 1) s
  let L := rowUpperLift (n := m + 1) ν ψ
  let J := rowPermutationLift ν ψ m
  have hNA' : IsUpperUni (N * A).val := hN.mul hA
  obtain ⟨a, C, hC, hz, hNA⟩ := upperUni_split_simple (n := m + 1) i hNA'
  let X := simpleUpperUnit (n := m + 1) i a
  let X₁ := P * X * P⁻¹
  let X₂ := D * X₁ * D⁻¹
  let C₁ := E⁻¹ * C * E
  let C₂ := S * C₁ * S⁻¹
  have hX : IsUpperUni X.val := simpleUpperUnit_upperUni (n := m + 1) i a
  have hX₁ : IsUpperUni X₁.val := by
    change IsUpperUni ((permMatrixUnit K (m + 1) τ *
      shearMatrixUnit (letterLeft_ne_letterRight (n := m + 1) i) a *
      (permMatrixUnit K (m + 1) τ)⁻¹).val)
    rw [shearMatrixUnit_conj_perm]
    exact isUpperUni_shear hτ a
  have hX₂ : IsUpperUni X₂.val := isUpperUni_conj_diag hD hX₁
  have hE₁ : IsDiagUnit E₁.val := isDiagUnit_perm_conj τ hE
  have hC₁ : IsUpperUni C₁.val := by
    have he := isUpperUni_conj_diag (D := E⁻¹) (isDiagUnit_inv hE) hC
    rw [show (E⁻¹)⁻¹ = E from inv_inv E] at he
    exact he
  have hz' : C₁.val (letterLeft (n := m + 1) i) (letterRight (n := m + 1) i) = 0 := by
    have he := diagUnit_conj_apply (D := E⁻¹) (U := C) (isDiagUnit_inv hE)
      (letterLeft (n := m + 1) i) (letterRight (n := m + 1) i)
    rw [inv_inv, hz, mul_zero, zero_mul] at he
    exact he
  have hC₂ : IsUpperUni C₂.val := isUpperUni_adj_conj (n := m + 1) i hC₁ hz'
  have hPP : S * S = 1 := Units.ext (permBlock_adjSwap_mul_self (n := m + 1) i)
  have hS : s * s = 1 := Equiv.swap_mul_self _ _
  have hJS : J s * J s = 1 := by rw [← J.map_mul, hS, J.map_one]
  have hPX : P * X = X₁ * P := by simp [X₁, mul_assoc]
  have hCE : C * E = E * C₁ := by simp [C₁, mul_assoc]
  have hDX : D * X₁ = X₂ * D := by simp [X₂, mul_assoc]
  have hPE : P * E = E₁ * P := by simp [E₁, mul_assoc]
  have hCS : C₁ * S = S * C₂ := by
    dsimp only [C₂]
    rw [mul_assoc S C₁, ← mul_assoc S S, hPP, one_mul, inv_eq_of_mul_eq_one_right hPP]
  have hNAL : L N * L A = L X * L C := by
    change rowUpperLift ν ψ N * rowUpperLift ν ψ A =
      rowUpperLift ν ψ X * rowUpperLift ν ψ C
    rw [rowUpperLift_mul_unitri_right ν ψ hN.inUpperBorel hA,
      rowUpperLift_mul_unitri_right ν ψ hX.inUpperBorel hC, ← hNA]
  have hPXL : J τ * L X = L X₁ * J τ :=
    rowPermutationLift_mul_upper ν ψ τ hX.inUpperBorel hX₁.inUpperBorel
  have hCEL : L C * L E = L E * L C₁ := rowUpperLift_diag_move_left ν ψ hE hC
  have hDXL : L D * L X₁ = L X₂ * L D := rowUpperLift_diag_move_right ν ψ hD hX₁
  have hPEL : J τ * L E = L E₁ * J τ :=
    rowPermutationLift_mul_upper ν ψ τ hE.inUpperBorel hE₁.inUpperBorel
  have hCSL' : J s * L C₁ = L C₂ * J s :=
    rowPermutationLift_mul_upper ν ψ s hC₁.inUpperBorel hC₂.inUpperBorel
  have hCSL : L C₁ * J s = J s * L C₂ := by
    calc
      _ = (J s * (J s * L C₁)) * J s := by
        rw [← mul_assoc (J s) (J s), hJS, one_mul]
      _ = _ := by rw [hCSL']; simp only [mul_assoc, hJS, mul_one]
  refine ⟨U * X₂, C₂ * R, hU.mul hX₂, hC₂.mul hR, ?_, ?_⟩
  · unfold chartUpperUnit
    rw [map_mul]
    exact chartReassociate hNA hPX hCE hDX hPE hCS
  · unfold chartUpperLift
    rw [J.map_mul]
    have he := chartReassociate (U := L U) (R := L R) hNAL hPXL hCEL hDXL hPEL hCSL
    change _ = rowTensorTranslation (rowDiagTensor ν ψ D.val E₁.val) *
      (L (U * X₂) * L (D * E₁) * (J τ * J s) * L (C₂ * R))
    rw [he]
    let t := rowDiagTensor ν ψ D.val E₁.val
    let T : Equiv.Perm ((Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ × (V ⊗[ℚ] V)) :=
      rowTensorTranslation t
    have hpair : L D * L E₁ = T * L (D * E₁) :=
      rowUpperLift_mul ν ψ hD.inUpperBorel hE₁.inUpperBorel
    have hleft : L U * L X₂ = L (U * X₂) :=
      rowUpperLift_mul_unitri_right ν ψ hU.inUpperBorel hX₂
    have hright : L C₂ * L R = L (C₂ * R) :=
      rowUpperLift_mul_unitri_right ν ψ hC₂.inUpperBorel hR
    have hcomm : L (U * X₂) * T = T * L (U * X₂) :=
      (rowUpperLift_commute_translation ν ψ (U * X₂) t).eq
    rw [hleft, hright, hpair, ← mul_assoc (L (U * X₂)) T, hcomm]
    change _ = T * _
    simp only [mul_assoc]

end Counting
