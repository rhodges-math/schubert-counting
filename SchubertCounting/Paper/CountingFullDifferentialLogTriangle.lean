module

public import SchubertCounting.Paper.CountingFullDifferentialLogCovariance

/-! # The exact tensor identity for the three flag representatives -/

@[expose] public section

namespace Counting

open Matrix FullDifferential
open scoped TensorProduct

variable {m : ℕ} {k K V : Type*} [CommRing k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module K V] [Module k V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ
local notation "edgeCost" => logStepCost (R := K)

/-- Reading a reversed matrix in identity order gives the reverse-order pivots in reversed
row labels. -/
theorem matrixLogPivots_reverse_mul (D : Derivation k K V) (A : U) :
    matrixLogPivots D (permMatrixUnit K (m + 1) Fin.revPerm * A) =
      orderedLogPivots D A Fin.revPerm ∘ Fin.revPerm := by
  let P := permMatrixUnit K (m + 1) Fin.revPerm
  have hp : P⁻¹ = P := inv_eq_of_mul_eq_one_right (Units.ext permBlock_rev_mul_self)
  funext i
  change matrixLogPivots D (P * A) i = matrixLogPivots D (P⁻¹ * A) i.rev.rev
  rw [hp, Fin.rev_rev]

private theorem diagLogPivots_mul_upperUni (D : Derivation k K V)
    {B C : U} (hB : InUpperBorel B.val) (hC : IsUpperUni C.val) :
    matrixDiagonalLogPivots D (B * C) = matrixDiagonalLogPivots D B := by
  funext i
  simp only [matrixDiagonalLogPivots, Units.val_mul,
    IsUpper.mul_apply_self hB.1 hC.1, hC.2, mul_one]

private theorem matrixDiagonalLogPivots_upperUni_eq_zero (D : Derivation k K V) {A : U}
    (hA : IsUpperUni A.val) :
    matrixDiagonalLogPivots D A = 0 := by
  funext i
  simp [matrixDiagonalLogPivots, hA.2]

/-- The normalized three flag paths meet at the indicated pivot tuples. -/
theorem matrixTriangle_logPivot_endpoints (D : Derivation k K V)
    {g U₁ B X₀ : U} (hfactor : g = U₁ * (permMatrixUnit K (m + 1) Fin.revPerm * B))
    (hU : IsUpperUni U₁.val) (hB : InUpperBorel B.val) (hX : IsUpperUni X₀.val)
    (hgl : ∀ i j, i < j → g.val i j = 0) (hgd : ∀ i, g.val i i ≠ 0)
    (σ : Equiv.Perm (Fin (m + 1))) :
    let R := permMatrixUnit K (m + 1) Fin.revPerm * B
    let X := X₀ * permMatrixUnit K (m + 1) σ
    orderedLogPivots D X Fin.revPerm = 0 ∧
      matrixLogPivots D (g * X) = matrixDiagonalLogPivots D g + matrixLogPivots D X ∧
      orderedLogPivots D (g * X) Fin.revPerm = orderedLogPivots D (R * X) Fin.revPerm ∧
      matrixLogPivots D (R * X) = matrixDiagonalLogPivots D B ∘ Fin.revPerm := by
  intro R X
  let P := permMatrixUnit K (m + 1)
  have hp : orderedLogPivots D (P σ) Fin.revPerm = 0 := by
    have h := orderedLogPivots_perm_upper D σ Fin.revPerm
      (B := (1 : U)) (inUpperBorel_one (n := m + 1) (Q := K))
    rw [mul_one, matrixDiagonalLogPivots_upperUni_eq_zero D (A := (1 : U)) isUpperUni_one] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · change orderedLogPivots D (X₀ * P σ) Fin.revPerm = 0
    rw [orderedLogPivots_reverse_mul_upper D hX.inUpperBorel, hp,
      matrixDiagonalLogPivots_upperUni_eq_zero D hX, add_zero]
  · rw [matrixLogPivots_mul_lower D hgl hgd]
    exact add_comm _ _
  · rw [hfactor, mul_assoc]
    change orderedLogPivots D (U₁ * (R * X)) Fin.revPerm = _
    rw [orderedLogPivots_reverse_mul_upper D hU.inUpperBorel,
      matrixDiagonalLogPivots_upperUni_eq_zero D hU, add_zero]
  · have he : R * X = P Fin.revPerm * ((B * X₀) * P σ) := by
      simp only [R, X, P, mul_assoc]
    rw [he, matrixLogPivots_reverse_mul D, orderedLogPivots_reverse_mul_upper D
      (hB.mul hX.inUpperBorel), hp, zero_add, diagLogPivots_mul_upperUni D hB hX]

private theorem logPivotPairing_add_right (a b c : Fin (m + 1) → V) :
    logPivotPairing (R := K) a (b + c) = logPivotPairing a b + logPivotPairing a c := by
  simp only [logPivotPairing, Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]

private theorem logPivotPairing_sub_right (a b c : Fin (m + 1) → V) :
    logPivotPairing (R := K) a (b - c) = logPivotPairing a b - logPivotPairing a c := by
  simp only [logPivotPairing, Pi.sub_apply, TensorProduct.tmul_sub, Finset.sum_sub_distrib]

/-- The three-flag tensor follows by summing the column changes on the normalized prefixes.
The fixed shift is the target diagonal and the lower pivots start at zero. -/
private theorem log_triangle_tensor_telescoping {r : ℕ} (δ : Fin (m + 1) → V)
    (p : ℕ → Fin (m + 1) → V)
    (F G H : ℕ → V ⊗[K] V) (T : V ⊗[K] V)
    (hp₀ : p 0 = 0) (hG₀ : G 0 = 0) (hF₀ : F 0 - H 0 = T)
    (hEdge : ∀ i < r, LogPivotEdge (p i) (p (i + 1)))
    (hF : ∀ i < r, (F (i + 1) - H (i + 1)) - (F i - H i) =
      -edgeCost (δ + p i) (δ + p (i + 1)))
    (hG : ∀ i < r, G (i + 1) - G i = -edgeCost (p i) (p (i + 1))) :
    T + logPivotPairing δ δ =
      F r - G r - H r + logPivotPairing δ (δ + p r) := by
  have hpath (j) (hj : j ≤ r) : F j - H j = T + G j - logPivotPairing δ (p j) := by
    induction j with
    | zero => simp [hp₀, hG₀, hF₀, logPivotPairing]
    | succ j ih =>
        have hj' : j < r := hj
        have h₁ := hF j hj'
        rw [logStepCost_translate (hEdge j hj'), logPivotPairing_sub_right] at h₁
        calc
          _ = (F j - H j) + ((F (j + 1) - H (j + 1)) - (F j - H j)) := by abel
          _ = _ := by rw [h₁, ih hj'.le, neg_add, ← hG j hj']; abel
  have hr := hpath r le_rfl
  rw [logPivotPairing_add_right]
  calc
    _ = (T + G r - logPivotPairing δ (p r)) - G r +
        (logPivotPairing δ δ + logPivotPairing δ (p r)) := by abel
    _ = _ := by rw [← hr]; abel

/-- With the middle flag normalized by an upper unitriangular representative, the triangle
identity follows by telescoping adjacent column exchanges. -/
theorem matrixLogExchangeTensor_triangle (D : Derivation k K V)
    {g U₁ B X₀ : U} (hfactor : g = U₁ * (permMatrixUnit K (m + 1) Fin.revPerm * B))
    (hU : IsUpperUni U₁.val) (hB : InUpperBorel B.val) (hX : IsUpperUni X₀.val)
    (hgl : ∀ i j, i < j → g.val i j = 0) (hgd : ∀ i, g.val i i ≠ 0)
    (word : List (Fin m)) :
    let R := permMatrixUnit K (m + 1) Fin.revPerm * B
    let X := X₀ * permMatrixUnit K (m + 1) (wordPerm word)
    let δ := matrixDiagonalLogPivots D g
    matrixLogExchangeTensor D g + logPivotPairing δ δ =
      matrixLogExchangeTensor D (g * X) - matrixLogExchangeTensor D X -
        matrixLogExchangeTensor D (R * X) + logPivotPairing δ (matrixLogPivots D (g * X)) := by
  intro R X δ
  let P := permMatrixUnit K (m + 1)
  let ρ (i : ℕ) : Equiv.Perm (Fin (m + 1)) := wordPerm (word.take i)
  let x (i : ℕ) := X₀ * P (ρ i)
  let Θ := matrixLogExchangeTensor (m := m) D
  let d := matrixLogPivots (m := m) D
  let dR (A : U) := orderedLogPivots D A Fin.revPerm
  let f (i : ℕ) := Θ (g * x i)
  let h (i : ℕ) := Θ (R * x i)
  let e (i : ℕ) := Θ (x i)
  let a (i : ℕ) := d (x i)
  have hx₀ : x 0 = X₀ := by simp [x, P, ρ, wordPerm]
  have hx (i) (hi : i < word.length) : x (i + 1) = x i * P (adjSwap word[i]) := by
    change X₀ * P (wordPerm (word.take (i + 1))) = _
    rw [List.take_succ_eq_append_getElem hi, wordPerm_append]
    simp [wordPerm, x, ρ, mul_assoc]
  have hEndpoints (i) := matrixTriangle_logPivot_endpoints D hfactor hU hB hX hgl hgd (ρ i)
  have hRevX (i) : dR (x i) = 0 := (hEndpoints i).1
  have hLower (i) : d (g * x i) = δ + a i := (hEndpoints i).2.1
  have hShared (i) : dR (g * x i) = dR (R * x i) := (hEndpoints i).2.2.1
  have hOpp (i) : d (R * x i) = matrixDiagonalLogPivots D B ∘ Fin.revPerm :=
    (hEndpoints i).2.2.2
  have hcol (Y : U) (i) (hi : i < word.length) :
      Θ (Y * x (i + 1)) - Θ (Y * x i) =
        edgeCost (dR (Y * x i)) (dR (Y * x (i + 1))) -
          edgeCost (d (Y * x i)) (d (Y * x (i + 1))) := by
    rw [hx i hi, ← mul_assoc]
    exact matrix_log_column_change D (Y * x i) word[i]
  have hf (i) (hi : i < word.length) :
      (f (i + 1) - h (i + 1)) - (f i - h i) = -edgeCost (δ + a i) (δ + a (i + 1)) := by
    have hg := hcol g i hi
    have hr := hcol R i hi
    rw [hShared i, hShared (i + 1), hLower i, hLower (i + 1)] at hg
    rw [hOpp i, hOpp (i + 1), logStepCost_self, sub_zero] at hr
    calc
      _ = (f (i + 1) - f i) - (h (i + 1) - h i) := by abel
      _ = _ := by
        change (Θ (g * x (i + 1)) - Θ (g * x i)) - (Θ (R * x (i + 1)) - Θ (R * x i)) = _
        rw [hg, hr]
        abel
  have he (i) (hi : i < word.length) :
      e (i + 1) - e i = -edgeCost (a i) (a (i + 1)) := by
    have h := hcol 1 i hi
    simp only [one_mul, hRevX, logStepCost_self, zero_sub] at h
    exact h
  have ha₀ : a 0 = 0 := by
    change d (x 0) = 0
    rw [hx₀]
    have hz := orderedLogPivots_perm_upper D 1 1 hX.inUpperBorel
    rw [map_one, one_mul, orderedLogPivots_one, matrixDiagonalLogPivots_upperUni_eq_zero D hX] at hz
    exact hz
  have he₀ : e 0 = 0 := by
    change Θ (x 0) = 0
    rw [hx₀]
    simpa using (matrixLogExchangeTensor_perm_upper D 1 hX.inUpperBorel)
  have hf₀ : f 0 - h 0 = Θ g := by
    change matrixLogExchangeTensor D (g * x 0) - matrixLogExchangeTensor D (R * x 0) =
      matrixLogExchangeTensor D g
    rw [hx₀, matrixLogExchangeTensor_mul_upperUni D hX]
    have heR : R * X₀ = P Fin.revPerm * (B * X₀) := by simp only [R, P, mul_assoc]
    rw [heR, matrixLogExchangeTensor_perm_upper D Fin.revPerm (hB.mul hX.inUpperBorel), sub_zero]
  have hEdge (i) (hi : i < word.length) : LogPivotEdge (a i) (a (i + 1)) := by
    change LogPivotEdge (matrixLogPivots D (x i)) (matrixLogPivots D (x (i + 1)))
    rw [hx i hi]
    exact matrix_log_column_edge D (x i) word[i]
  have ht := log_triangle_tensor_telescoping δ a f e h (Θ g) ha₀ he₀ hf₀ hEdge hf he
  have hEnd : x word.length = X := by
    change X₀ * P (wordPerm (word.take word.length)) = X₀ * P (wordPerm word)
    rw [List.take_length]
  have heEnd : d (g * x word.length) = δ + a word.length := hLower _
  rw [← heEnd] at ht
  simpa only [f, e, h, hEnd, Θ, d] using ht

end Counting
