module

public import SchubertCounting.Paper.CountingSpanChartForm

/-! # Appending the original target diagonal to the insertion tensor -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Appending all diagonal values adds their squares and the pairings with the earlier diagonal. -/
theorem ChartTriangularTensor.append_diagonal {p : List V} {t : V ⊗[ℚ] V}
    (ht : ChartTriangularTensor p t) {n : ℕ}
    (d c : Fin n → V) (hc : ∀ j, c j ∈ chartIntegralSpan p) :
    ChartTriangularTensor (p ++ List.ofFn d)
      (t + (∑ j, c j ⊗ₜ[ℚ] d j) + (∑ j, d j ⊗ₜ[ℚ] d j)) := by
  induction n with
  | zero => simpa using ht
  | succ n ih =>
    have h := ih (fun i => d i.castSucc) (fun i => c i.castSucc) (fun i => hc i.castSucc)
    have hcl :
      c (Fin.last n) ∈ chartIntegralSpan (p ++ List.ofFn (fun i : Fin n => d i.castSucc)) :=
      chartIntegralSpan_append_le p _ (hc (Fin.last n))
    have he := h.snoc (v := d (Fin.last n)) hcl
    convert he using 1
    · simp only [List.ofFn_succ', List.concat_eq_append, List.append_assoc]
    · simp only [Fin.sum_univ_castSucc (n := n)]
      abel

variable {m : ℕ} {K Γ : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

/-- A diagonal matrix uses the same lift in the lower and upper orders. -/
theorem rowLowerLift_diag_eq_upper (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {D : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ} (hD : IsDiagUnit D.val) :
    rowLowerLift ν ψ D = rowUpperLift ν ψ D := by
  exact (rowTriangularLift_eq ν ψ Fin.revPerm 1 D
    (isDiagUnit_rowOrderFactor Fin.revPerm hD).inUpperBorel
    (isDiagUnit_rowOrderFactor 1 hD).inUpperBorel).trans (rowTriangularLift_one ν ψ D)

/-- The lower unitriangular left factor contributes no correction when its diagonal is restored. -/
theorem rowLowerLift_mul_diag (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {L D : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (hL : IsLowerUni L.val) (hD : IsDiagUnit D.val) :
    rowLowerLift ν ψ (L * D) = rowLowerLift ν ψ L * rowUpperLift ν ψ D := by
  have hL' := rowOrderFactor_rev_upperUni hL
  have hD' := isDiagUnit_rowOrderFactor Fin.revPerm hD
  have h := rowTriangularLift_mul ν ψ Fin.revPerm L D hL'.inUpperBorel hD'.inUpperBorel
  have he : rowDiagTensor ν ψ (rowOrderFactor Fin.revPerm L).val
      (rowOrderFactor Fin.revPerm D).val = 0 := by simp [rowDiagTensor, hL'.2]
  rw [he, rowTensorTranslation_zero, one_mul] at h
  change rowLowerLift ν ψ L * rowLowerLift ν ψ D = rowLowerLift ν ψ (L * D) at h
  rw [rowLowerLift_diag_eq_upper ν ψ hD] at h
  exact h.symm

/-- Moving the old diagonal to the right of the permutation and attaching the target diagonal
adds only the previous-to-new diagonal pairing. -/
theorem ChartUpperForm.appendDiagonal
    {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V}
    {τ : Equiv.Perm (Fin (m + 1))} {p : List V}
    {B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    {T : Equiv.Perm ((Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ × (V ⊗[ℚ] V))}
    (F : ChartUpperForm ν ψ τ p B T)
    {D : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ} (hD : IsDiagUnit D.val) :
    ∃ Λ N η, IsDiagUnit Λ.val ∧ IsUpperUni N.val ∧
      B * D = F.left * permMatrixUnit K (m + 1) τ * Λ * N ∧
      T * rowUpperLift ν ψ D =
        rowTensorTranslation η * (rowUpperLift ν ψ F.left * rowPermutationLift ν ψ m τ *
          rowUpperLift ν ψ Λ * rowUpperLift ν ψ N) ∧
      ChartTriangularTensor (p ++ List.ofFn (fun j => ψ (val0 ν (D.val j j))))
        (η + rowDiagTensor ν ψ D.val D.val) := by
  let P := permMatrixUnit K (m + 1) τ
  let E := rowOrderFactor τ F.diag
  let N := D⁻¹ * F.right * D
  let L := rowUpperLift (n := m + 1) ν ψ
  let J := rowPermutationLift ν ψ m τ
  let c (j : Fin (m + 1)) := ψ (val0 ν (E.val j j))
  let d (j : Fin (m + 1)) := ψ (val0 ν (D.val j j))
  let e := rowDiagTensor ν ψ E.val D.val
  have hE : IsDiagUnit E.val := isDiagUnit_rowOrderFactor τ F.diagUnit
  have hN : IsUpperUni N.val := by
    have h := isUpperUni_conj_diag (D := D⁻¹) (isDiagUnit_inv hD) F.rightUni
    rw [show (D⁻¹)⁻¹ = D from inv_inv D] at h
    exact h
  have hDcomm : F.right * D = D * N := by simp [N, mul_assoc]
  have hEcomm : F.diag * P = P * E := by simp [P, E, rowOrderFactor, mul_assoc]
  have hDlift : L F.right * L D = L D * L N :=
    rowUpperLift_diag_move_left ν ψ hD F.rightUni
  have hElift : L F.diag * J = J * L E := by
    have hconj : P * E * P⁻¹ = F.diag := by simp [P, E, rowOrderFactor, mul_assoc]
    have h := rowPermutationLift_mul_upper ν ψ τ hE.inUpperBorel
      (hconj.symm ▸ F.diagUnit.inUpperBorel)
    change J * L E = L (P * E * P⁻¹) * J at h
    rw [hconj] at h
    exact h.symm
  have hpair : L E * L D = rowTensorTranslation e * L (E * D) :=
    rowUpperLift_mul ν ψ hE.inUpperBorel hD.inUpperBorel
  have hc (j : Fin (m + 1)) : c j ∈ chartIntegralSpan p := by
    change ψ (val0 ν ((permBlock τ⁻¹ * F.diag.val * permBlock τ :
      Matrix (Fin (m + 1)) (Fin (m + 1)) K) j j)) ∈ chartIntegralSpan p
    rw [permBlock_mul_mul_permBlock_apply]
    exact F.diagValues (τ j)
  refine ⟨E * D, N, F.tensor + e, isDiagUnit_mul hE hD, hN, ?_, ?_, ?_⟩
  · conv_lhs => rw [F.matrix_eq]
    unfold chartUpperUnit
    change F.left * F.diag * P * F.right * D = F.left * P * (E * D) * N
    calc
      _ = F.left * (F.diag * P) * (F.right * D) := by simp only [mul_assoc]
      _ = _ := by rw [hDcomm, hEcomm]; simp only [mul_assoc]
  · conv_lhs => rw [F.lift_eq]
    let Te : Equiv.Perm ((Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ × (V ⊗[ℚ] V)) :=
      rowTensorTranslation e
    have hcomm : (L F.left * J) * Te = Te * (L F.left * J) :=
      ((rowUpperLift_commute_translation ν ψ F.left e).mul_left
        (rowPermutationLift_commute_translation ν ψ τ e)).eq
    change (rowTensorTranslation F.tensor * (L F.left * L F.diag * J * L F.right)) * L D = _
    calc
      _ = rowTensorTranslation F.tensor * (L F.left * (L F.diag * J) * (L F.right * L D)) := by
        simp only [mul_assoc]
      _ = rowTensorTranslation F.tensor * (((L F.left * J) * (L E * L D)) * L N) := by
        rw [hElift, hDlift]
        simp only [mul_assoc]
      _ = rowTensorTranslation F.tensor * ((Te * (L F.left * J)) * L (E * D) * L N) := by
        rw [hpair, ← mul_assoc (L F.left * J), hcomm]
      _ = _ := by
        change _ = rowTensorTranslation (F.tensor + e) * ((L F.left * J) * L (E * D) * L N)
        rw [← rowTensorTranslation_add]
        change _ = (rowTensorTranslation F.tensor * Te) * _
        simp only [mul_assoc]
  · exact F.tensorTri.append_diagonal d c hc

end Counting
