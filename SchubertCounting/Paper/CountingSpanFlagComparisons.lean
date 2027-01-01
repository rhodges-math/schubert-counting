module

public import SchubertCounting.Paper.CountingSpanFlagLifts

/-! # The comparisons between the third flag and the two original flags -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]
variable {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V} {S : Submodule ℚ V}

/-- The first comparison strips right unitriangular factors from both upper descriptions. -/
theorem chartFlag_first_comparison
    {a z v : Equiv.Perm (Fin (m + 1))} {pF pH : List V}
    (F : ChartFlagLift ν ψ a z pF) (H : ChartFlagLift ν ψ a v pH)
    {U B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (hU : IsUpperUni U.val) (hB : InUpperBorel B.val)
    (hF : ∀ x ∈ pF, x ∈ S) (hH : ∀ x ∈ pH, x ∈ S) (he : U * H.repr = F.repr * B) :
    RowDiagValuesIn ν ψ S B.val ∧
      RowLiftEqModulo S (rowUpperLift ν ψ U * H.lift) (F.lift * rowUpperLift ν ψ B) := by
  have hU' : InUpperBorel (rowOrderFactor 1 U).val := by
    simpa [rowOrderFactor] using hU.inUpperBorel
  have hH' : InUpperBorel (rowOrderFactor 1 H.upperLeft).val := by
    simpa [rowOrderFactor] using H.upperLeftBorel
  have hF' : InUpperBorel (rowOrderFactor 1 F.upperLeft).val := by
    simpa [rowOrderFactor] using F.upperLeftBorel
  have hE : U * H.upperLeft * permMatrixUnit K (m + 1) a * H.upper.right =
      F.upperLeft * permMatrixUnit K (m + 1) a * F.upper.right * B := by
    rw [H.repr_upper, F.repr_upper] at he
    simpa only [mul_assoc] using he
  obtain ⟨hBs, h⟩ := chartTransition_rightFactors 1 a hU' hH' hF' hB
    F.upper.rightUni H.upper.rightUni (rowDiagValuesIn_of_ones hU.2)
    (H.upperLeft_values hH) (F.upperLeft_values hF) hE
  simp only [rowTriangularLift_one] at h
  have hHmod := (H.lift_mod_upper hH).mul_left
    (fun t => rowUpperLift_commute_translation ν ψ U t)
  have hFmod := (F.lift_mod_upper hF).symm.mul_right (rowUpperLift ν ψ B)
  refine ⟨hBs, (hHmod.trans ?_).trans hFmod⟩
  simpa only [mul_assoc] using h

/-- The second comparison transports the upper factors of the original flag into the lower
order of the third flag. -/
theorem chartFlag_second_comparison
    {a a' z : Equiv.Perm (Fin (m + 1))} {pG pH : List V}
    (G : ChartFlagLift ν ψ a' z pG) (H : ChartFlagLift ν ψ a (Fin.revPerm * a') pH)
    {Λ N B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (hΛ : IsDiagUnit Λ.val) (hN : IsUpperUni N.val) (hB : InUpperBorel B.val)
    (hΛs : RowDiagValuesIn ν ψ S Λ.val) (hG : ∀ x ∈ pG, x ∈ S)
    (he : permMatrixUnit K (m + 1) Fin.revPerm * Λ * N * G.repr = H.repr * B) :
    RowDiagValuesIn ν ψ S B.val ∧ RowLiftEqModulo S
      (rowPermutationLift ν ψ m Fin.revPerm * rowUpperLift ν ψ Λ * rowUpperLift ν ψ N * G.lift)
      (H.lift * rowUpperLift ν ψ B) := by
  let r : Equiv.Perm (Fin (m + 1)) := Fin.revPerm
  let v := r * a'
  let P := permMatrixUnit K (m + 1) r
  let X := Λ * N * G.upperLeft
  let C := P * X * P⁻¹
  let L := rowUpperLift (n := m + 1) ν ψ
  let J := rowPermutationLift ν ψ m
  have hX : InUpperBorel X.val := (hΛ.inUpperBorel.mul hN.inUpperBorel).mul G.upperLeftBorel
  have hXs : RowDiagValuesIn ν ψ S X.val :=
    rowDiagValuesIn_mul_upper (hΛ.inUpperBorel.mul hN.inUpperBorel) G.upperLeftBorel
      (rowDiagValuesIn_mul_upper hΛ.inUpperBorel hN.inUpperBorel hΛs
        (rowDiagValuesIn_of_ones hN.2)) (G.upperLeft_values hG)
  have hCeq : rowOrderFactor r C = X := by simp [rowOrderFactor, C, P, mul_assoc]
  have hC : InUpperBorel (rowOrderFactor r C).val := by rwa [hCeq]
  have hCs : RowDiagValuesIn ν ψ S C.val := by
    apply (rowDiagValuesIn_orderFactor_iff r).mp
    rw [hCeq]
    exact hXs
  have hH : InUpperBorel (rowOrderFactor r H.lower).val :=
    (rowOrderFactor_rev_upperUni H.lowerUni).inUpperBorel
  have hHs : RowDiagValuesIn ν ψ S H.lower.val := rowDiagValuesIn_of_ones H.lowerUni.2
  have hI : InUpperBorel (rowOrderFactor r
      (1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ)).val := by
    simpa [rowOrderFactor] using (inUpperBorel_one (n := m + 1) (Q := K))
  have hIu : IsUpperUni (1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ).val := isUpperUni_one
  have hIs : RowDiagValuesIn ν ψ S
      (1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ).val :=
    rowDiagValuesIn_of_ones hIu.2
  have hCP : C * permMatrixUnit K (m + 1) v = P * X * permMatrixUnit K (m + 1) a' := by
    change C * (permMatrixUnit K (m + 1)) (r * a') = _
    rw [map_mul]
    simp [C, P, mul_assoc]
  have hE : C * 1 * permMatrixUnit K (m + 1) v * G.upper.right =
      H.lower * permMatrixUnit K (m + 1) v * 1 * B := by
    simp only [mul_one, hCP]
    rw [G.repr_upper] at he
    simpa only [P, X, r, v, ChartFlagLift.repr, mul_assoc] using he
  obtain ⟨hBs, h⟩ := chartTransition_rightFactors r v hC hI hH hB hIu G.upper.rightUni
    hCs hIs hHs hE
  simp only [rowTriangularLift_oneMatrix, mul_one, rowUpperLift_one] at h
  have hX' : InUpperBorel (rowOrderFactor 1 X).val := by simpa [rowOrderFactor] using hX
  have hJ := rowPermutationLift_mul_triangular ν ψ r 1 r (B := X) (C := C) rfl hX' hC
  rw [rowTriangularLift_one] at hJ
  have hJv : J v = J r * J a' := J.map_mul r a'
  have hBridge : (J r * L X) * (J a' * L G.upper.right) =
      rowTriangularLift ν ψ r C * J v * L G.upper.right := by
    change (J r * rowUpperLift ν ψ X) * (J a' * L G.upper.right) = _
    rw [hJ, hJv]
    simp only [mul_assoc, J]
  have hProducts : RowLiftEqModulo S (L Λ * L N * L G.upperLeft) (L X) := by
    change RowLiftEqModulo S (rowUpperLift ν ψ Λ * rowUpperLift ν ψ N *
      rowUpperLift ν ψ G.upperLeft) (rowUpperLift ν ψ X)
    rw [rowUpperLift_mul_unitri_right ν ψ hΛ.inUpperBorel hN]
    exact rowUpperLift_mul_mod (hΛ.inUpperBorel.mul hN.inUpperBorel) G.upperLeftBorel
      (rowDiagValuesIn_mul_upper hΛ.inUpperBorel hN.inUpperBorel hΛs
        (rowDiagValuesIn_of_ones hN.2)) (G.upperLeft_values hG)
  have hStep := ((hProducts.mul_left (fun t =>
    rowPermutationLift_commute_translation ν ψ r t)).mul_right (J a' * L G.upper.right)).trans
      ((RowLiftEqModulo.of_eq hBridge).trans h)
  have hc (t : V ⊗[ℚ] V) : Commute (J r * L Λ * L N) (rowTensorTranslation t) :=
    ((rowPermutationLift_commute_translation ν ψ r t).mul_left
      (rowUpperLift_commute_translation ν ψ Λ t)).mul_left
        (rowUpperLift_commute_translation ν ψ N t)
  have hFrom := (G.lift_mod_upper hG).mul_left hc
  refine ⟨hBs, hFrom.trans ?_⟩
  simpa only [mul_assoc, J, L, ChartFlagLift.lift, rowLowerLift, r, v] using hStep

end Counting
