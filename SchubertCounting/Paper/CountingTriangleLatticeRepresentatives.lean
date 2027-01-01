module

public import SchubertCounting.Paper.CountingSpanThreeFlags
public import SchubertCounting.Paper.CountingTriangleLatticeChart

/-! # Representatives of the three flags with a common middle normalization -/

@[expose] public section

namespace Counting

open Matrix

variable {m : ℕ} {K Γ V : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

private noncomputable def upperUnit
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hB : InUpperBorel B) : U :=
  ⟨B, hB.exists_inv.choose, hB.exists_inv.choose_spec.2.2, hB.exists_inv.choose_spec.2.1⟩

/-- When the middle flag is normalized, its images under the target and the opposite
right factors still represent the first and third charts. -/
theorem ThreeFlagSpanData.exists_normalized_triangle
    {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V} {u v w : Equiv.Perm (Fin (m + 1))}
    {g F G b : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (D : ThreeFlagSpanData ν ψ u v w g F G)
    (hb : InUpperBorel b) (he : g * G = F * b) :
    ∃ X₀ C_F C_G C_H : U, IsUpperUni X₀.val ∧
      InUpperBorel C_F.val ∧ InUpperBorel C_G.val ∧ InUpperBorel C_H.val ∧
      let X := X₀ * permMatrixUnit K (m + 1) (Fin.revPerm * v)
      let R := permMatrixUnit K (m + 1) Fin.revPerm * (D.target.diagonal * D.target.right)
      (D.target.target * X).val = D.firstPath.repr * C_F.val ∧
        X.val = D.secondPath.repr * C_G.val ∧ (R * X).val = D.thirdPath.repr * C_H.val := by
  obtain ⟨Y, hY⟩ := D.secondPath.exists_flagLift ν ψ
  obtain ⟨X₀, C, h₀, hC, hYC⟩ := upperOrbit_unitriangular_left
    (hY.symm ▸ D.secondPath.inRichardson.1 :
      InUpperOrbit (Fin.revPerm * v) Y.repr.val)
  let A := D.target
  let X := X₀ * permMatrixUnit K (m + 1) (Fin.revPerm * v)
  let R := permMatrixUnit K (m + 1) Fin.revPerm * (A.diagonal * A.right)
  let F₀ := upperUnit D.firstRight D.firstRightBorel
  let G₀ := upperUnit D.secondRight D.secondRightBorel
  let H₀ := upperUnit D.thirdRight D.thirdRightBorel
  let B := upperUnit b hb
  let E := C * G₀
  let C_F := F₀ * B * E⁻¹
  let C_H := H₀ * C_F
  have hE : InUpperBorel E.val := hC.mul D.secondRightBorel
  have hF₀ : InUpperBorel C_F.val := (D.firstRightBorel.mul hb).mul hE.unit_inv_mem
  have hEX : X.val * E.val = G := by
    change X.val * (C.val * D.secondRight) = _
    rw [← Matrix.mul_assoc, ← Units.val_mul X C, ← hYC, hY, ← D.second_eq]
  have hGX : X.val = D.secondPath.repr * C.inv := calc
    _ = (X * C).val * C.inv := by
      rw [Units.val_mul X C, Matrix.mul_assoc, C.val_inv, Matrix.mul_one]
    _ = _ := by rw [← hYC, hY]
  have hF : (A.target * X).val = D.firstPath.repr * C_F.val := calc
    _ = ((A.target * X).val * E.val) * E.inv := by
      rw [Matrix.mul_assoc, E.val_inv, Matrix.mul_one]
    _ = F * b * E.inv := by
      rw [Units.val_mul, A.target_eq, Matrix.mul_assoc g X.val E.val, hEX, he]
    _ = _ := by
      change F * b * E.inv = D.firstPath.repr * (D.firstRight * b * E.inv)
      simpa only [Matrix.mul_assoc] using congrArg (fun Z => Z * b * E.inv) D.first_eq
  have hR : A.target = A.left * R := by
    rw [A.matrix_eq]
    simp only [R, mul_assoc]
  have hRX : (R * X).val = A.left.inv * (A.target * X).val := by
    rw [hR, mul_assoc A.left R X, Units.val_mul A.left (R * X), ← Matrix.mul_assoc, A.left.inv_val,
      Matrix.one_mul]
  have hH : (R * X).val = D.thirdPath.repr * C_H.val := by
    rw [hRX, hF, ← D.third_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, A.left.inv_val,
      Matrix.one_mul]
    simp only [C_H, H₀, upperUnit, Units.val_mul, Matrix.mul_assoc]
  exact ⟨X₀, C_F, C⁻¹, C_H, h₀, hF₀, hC.unit_inv_mem, D.thirdRightBorel.mul hF₀,
    hF, hGX, hH⟩

end Counting
