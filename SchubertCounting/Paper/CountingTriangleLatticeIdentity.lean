module

public import SchubertCounting.Paper.CountingTriangleLatticeCovariance

/-! # The exact tensor identity for the three flag representatives -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {K Γ V : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

omit [Module ℚ V] in
/-- Reading a reversed matrix in identity order gives the reverse-order pivots in reversed
row labels. -/
theorem matrixPivotValues_reverse_mul (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) (A : U) :
    matrixPivotValues ν ψ (permMatrixUnit K (m + 1) Fin.revPerm * A) =
      orderedPivotValues ν ψ A Fin.revPerm ∘ Fin.revPerm := by
  let P := permMatrixUnit K (m + 1) Fin.revPerm
  have hp : P⁻¹ = P := inv_eq_of_mul_eq_one_right (Units.ext permBlock_rev_mul_self)
  funext i
  change matrixPivotValues ν ψ (P * A) i = matrixPivotValues ν ψ (P⁻¹ * A) i.rev.rev
  rw [hp, Fin.rev_rev]

omit [Module ℚ V] in
private theorem diagValues_mul_upperUni (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {B C : U} (hB : InUpperBorel B.val) (hC : IsUpperUni C.val) :
    matrixDiagonalValues ν ψ (B * C) = matrixDiagonalValues ν ψ B := by
  funext i
  simp only [matrixDiagonalValues, Units.val_mul,
    IsUpper.mul_apply_self hB.1 hC.1, hC.2, mul_one]

omit [Module ℚ V] in
private theorem matrixDiagonalValues_upperUni_eq_zero (ν : AddValuation K (WithTop Γ))
    (ψ : Γ →+ V) {A : U} (hA : IsUpperUni A.val) :
    matrixDiagonalValues ν ψ A = 0 := by
  funext i
  simp [matrixDiagonalValues, hA.2]

omit [Module ℚ V] in
/-- The normalized three flag paths meet at the indicated pivot tuples. -/
theorem matrixTriangle_pivot_endpoints (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {g U₁ B X₀ : U} (hfactor : g = U₁ * (permMatrixUnit K (m + 1) Fin.revPerm * B))
    (hU : IsUpperUni U₁.val) (hB : InUpperBorel B.val) (hX : IsUpperUni X₀.val)
    (hgl : ∀ i j, i < j → g.val i j = 0) (hgd : ∀ i, g.val i i ≠ 0)
    (σ : Equiv.Perm (Fin (m + 1))) :
    let R := permMatrixUnit K (m + 1) Fin.revPerm * B
    let X := X₀ * permMatrixUnit K (m + 1) σ
    orderedPivotValues ν ψ X Fin.revPerm = 0 ∧
      matrixPivotValues ν ψ (g * X) = matrixDiagonalValues ν ψ g + matrixPivotValues ν ψ X ∧
      orderedPivotValues ν ψ (g * X) Fin.revPerm = orderedPivotValues ν ψ (R * X) Fin.revPerm ∧
      matrixPivotValues ν ψ (R * X) = matrixDiagonalValues ν ψ B ∘ Fin.revPerm := by
  intro R X
  let P := permMatrixUnit K (m + 1)
  have hp : orderedPivotValues ν ψ (P σ) Fin.revPerm = 0 := by
    have h := orderedPivotValues_perm_upper ν ψ σ Fin.revPerm
      (B := (1 : U)) (inUpperBorel_one (n := m + 1) (Q := K))
    rw [mul_one, matrixDiagonalValues_upperUni_eq_zero ν ψ (A := (1 : U)) isUpperUni_one] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · change orderedPivotValues ν ψ (X₀ * P σ) Fin.revPerm = 0
    rw [orderedPivotValues_reverse_mul_upper ν ψ hX.inUpperBorel, hp,
      matrixDiagonalValues_upperUni_eq_zero ν ψ hX, add_zero]
  · rw [matrixPivotValues_mul_lower ν ψ hgl hgd]
    exact add_comm _ _
  · rw [hfactor, mul_assoc]
    change orderedPivotValues ν ψ (U₁ * (R * X)) Fin.revPerm = _
    rw [orderedPivotValues_reverse_mul_upper ν ψ hU.inUpperBorel,
      matrixDiagonalValues_upperUni_eq_zero ν ψ hU, add_zero]
  · have he : R * X = P Fin.revPerm * ((B * X₀) * P σ) := by
      simp only [R, X, P, mul_assoc]
    rw [he, matrixPivotValues_reverse_mul ν ψ, orderedPivotValues_reverse_mul_upper ν ψ
      (hB.mul hX.inUpperBorel), hp, zero_add, diagValues_mul_upperUni ν ψ hB hX]

private theorem pivotStepCost_same (a : Fin (m + 1) → V) : pivotStepCost a a = 0 := by
  simp [pivotStepCost]

/-- With the middle flag normalized by an upper unitriangular representative, the triangle
identity follows by telescoping adjacent column exchanges. -/
theorem matrixExchangeTensor_triangle (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {g U₁ B X₀ : U} (hfactor : g = U₁ * (permMatrixUnit K (m + 1) Fin.revPerm * B))
    (hU : IsUpperUni U₁.val) (hB : InUpperBorel B.val) (hX : IsUpperUni X₀.val)
    (hgl : ∀ i j, i < j → g.val i j = 0) (hgd : ∀ i, g.val i i ≠ 0)
    (word : List (Fin m)) :
    let R := permMatrixUnit K (m + 1) Fin.revPerm * B
    let X := X₀ * permMatrixUnit K (m + 1) (wordPerm word)
    let δ := matrixDiagonalValues ν ψ g
    matrixExchangeTensor ν ψ g + pivotPairing δ δ =
      matrixExchangeTensor ν ψ (g * X) - matrixExchangeTensor ν ψ X -
        matrixExchangeTensor ν ψ (R * X) + pivotPairing δ (matrixPivotValues ν ψ (g * X)) := by
  intro R X δ
  let P := permMatrixUnit K (m + 1)
  let ρ (i : ℕ) : Equiv.Perm (Fin (m + 1)) := wordPerm (word.take i)
  let x (i : ℕ) := X₀ * P (ρ i)
  let Θ := matrixExchangeTensor (m := m) ν ψ
  let d := matrixPivotValues (m := m) ν ψ
  let dR (A : U) := orderedPivotValues ν ψ A Fin.revPerm
  let f (i : ℕ) := Θ (g * x i)
  let h (i : ℕ) := Θ (R * x i)
  let e (i : ℕ) := Θ (x i)
  let a (i : ℕ) := d (x i)
  have hx₀ : x 0 = X₀ := by simp [x, P, ρ, wordPerm]
  have hx (i) (hi : i < word.length) : x (i + 1) = x i * P (adjSwap word[i]) := by
    change X₀ * P (wordPerm (word.take (i + 1))) = _
    rw [List.take_succ_eq_append_getElem hi, wordPerm_append]
    simp [wordPerm, x, ρ, mul_assoc]
  have hEndpoints (i) := matrixTriangle_pivot_endpoints ν ψ hfactor hU hB hX hgl hgd (ρ i)
  have hRevX (i) : dR (x i) = 0 := (hEndpoints i).1
  have hLower (i) : d (g * x i) = δ + a i := (hEndpoints i).2.1
  have hShared (i) : dR (g * x i) = dR (R * x i) := (hEndpoints i).2.2.1
  have hOpp (i) : d (R * x i) = matrixDiagonalValues ν ψ B ∘ Fin.revPerm :=
    (hEndpoints i).2.2.2
  have hcol (Y : U) (i) (hi : i < word.length) :
      Θ (Y * x (i + 1)) - Θ (Y * x i) =
        pivotStepCost (dR (Y * x i)) (dR (Y * x (i + 1))) -
          pivotStepCost (d (Y * x i)) (d (Y * x (i + 1))) := by
    rw [hx i hi, ← mul_assoc]
    exact matrix_column_change ν ψ (Y * x i) word[i]
  have hf (i) (hi : i < word.length) :
      (f (i + 1) - h (i + 1)) - (f i - h i) = -pivotStepCost (δ + a i) (δ + a (i + 1)) := by
    have hg := hcol g i hi
    have hr := hcol R i hi
    rw [hShared i, hShared (i + 1), hLower i, hLower (i + 1)] at hg
    rw [hOpp i, hOpp (i + 1), pivotStepCost_same, sub_zero] at hr
    calc
      _ = (f (i + 1) - f i) - (h (i + 1) - h i) := by abel
      _ = _ := by
        change (Θ (g * x (i + 1)) - Θ (g * x i)) - (Θ (R * x (i + 1)) - Θ (R * x i)) = _
        rw [hg, hr]
        abel
  have he (i) (hi : i < word.length) :
      e (i + 1) - e i = -pivotStepCost (a i) (a (i + 1)) := by
    have h := hcol 1 i hi
    simp only [one_mul, hRevX, pivotStepCost_same, zero_sub] at h
    exact h
  have ha₀ : a 0 = 0 := by
    change d (x 0) = 0
    rw [hx₀]
    have hz := orderedPivotValues_perm_upper ν ψ 1 1 hX.inUpperBorel
    rw [map_one, one_mul, orderedPivotValues_one,
      matrixDiagonalValues_upperUni_eq_zero ν ψ hX] at hz
    exact hz
  have he₀ : e 0 = 0 := by
    change Θ (x 0) = 0
    rw [hx₀]
    simpa using (matrixExchangeTensor_perm_upper ν ψ 1 hX.inUpperBorel)
  have hf₀ : f 0 - h 0 = Θ g := by
    change matrixExchangeTensor ν ψ (g * x 0) - matrixExchangeTensor ν ψ (R * x 0) =
      matrixExchangeTensor ν ψ g
    rw [hx₀, matrixExchangeTensor_mul_upperUni ν ψ hX]
    have heR : R * X₀ = P Fin.revPerm * (B * X₀) := by simp only [R, P, mul_assoc]
    rw [heR, matrixExchangeTensor_perm_upper ν ψ Fin.revPerm (hB.mul hX.inUpperBorel), sub_zero]
  have ht := triangle_tensor_telescoping δ a f e h (Θ g) ha₀ he₀ hf₀ hf he
  have hEnd : x word.length = X := by
    change X₀ * P (wordPerm (word.take word.length)) = X₀ * P (wordPerm word)
    rw [List.take_length]
  have heEnd : d (g * x word.length) = δ + a word.length := hLower _
  rw [← heEnd] at ht
  simpa only [f, e, h, hEnd, Θ, d] using ht

end Counting
