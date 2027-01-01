module

public import SchubertCounting.Paper.CountingBlockChartPattern

/-! # Checking the block chart equations -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix

variable {n : ℕ} {K : Type*} [Field K]

/-- A lower triangular target is in the chart precisely when the conjugate
of its inverse-shear transform satisfies the upper triangular pattern. -/
theorem chartSolution_iff_inverseShear_upper {a a' z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    {T : Matrix (Fin n) (Fin n) K} (hT : ∀ i j, i < j → T i j = 0)
    (hD : ∀ i, T i i ≠ 0) (q : Fin (numParams a a' z) → K) :
    let S := shearXInv a z (xPart (paramCount a z) q) * T *
      shearX a' z (yPart (paramCount a z) q)
    ChartSolution a a' z T q ↔ (∀ i, q i ≠ 0) ∧ ∀ i j, j < i → S (z i) (z j) = 0 := by
  let x := xPart (paramCount a z) q
  let y := yPart (paramCount a z) q
  let X := shearX a z x
  let Xi := shearXInv a z x
  let Y := shearX a' z y
  let Yi := shearXInv a' z y
  let S := Xi * T * Y
  have hX := isLowerUni_shearX hz x
  have hXi := isLowerUni_shearXInv hz x
  have hY := isLowerUni_shearX hz' y
  have hYi := isLowerUni_shearXInv hz' y
  have hXiX : Xi * X = 1 := shearXInv_mul_shearX _ _ _
  have hXXi : X * Xi = 1 := shearX_mul_shearXInv _ _ _
  have hYiY : Yi * Y = 1 := shearXInv_mul_shearX _ _ _
  have hYYi : Y * Yi = 1 := shearX_mul_shearXInv _ _ _
  rw [chartSolution_iff hz hz' hT hD]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨s, hs⟩
    have hT' : T = X * spaceElem s * Yi := by
      ext i j
      rcases lt_or_ge i j with h | h
      · rw [hT i j h, lower_mul (lower_mul hX.1 (spaceElem_lower s)) hYi.1 i j h]
      · let e := LowerPos.mk i j h
        exact (hs e).trans (mul_spaceElem_mul_eq X Yi s e).symm
    have hS : S = spaceElem s := by
      change Xi * T * Y = _
      rw [hT', show Xi * (X * spaceElem s * Yi) * Y = (Xi * X) * spaceElem s * (Yi * Y) by
        simp only [mul_assoc], hXiX, hYiY, one_mul, mul_one]
    intro i j h
    change S (z i) (z j) = 0
    rw [hS]
    exact spaceElem_perm_upper s i j h
  · intro h
    let s (f : AllowedPos z) := S f.val.row f.val.col
    have hS : S = spaceElem s := eq_spaceElem (lower_mul (lower_mul hXi.1 hT) hY.1) h
    have hT' : T = X * spaceElem s * Yi := by
      rw [← hS, show X * S * Yi = (X * Xi) * T * (Y * Yi) by
        dsimp only [S]
        simp only [mul_assoc], hXXi, hYYi, one_mul, mul_one]
    refine ⟨s, fun e => ?_⟩
    exact (congrArg (fun M : Matrix (Fin n) (Fin n) K => M e.row e.col) hT').trans
      (mul_spaceElem_mul_eq X Yi s e)

/-- The opposite block-sum chart has only its two diagonal sets of constraints on the inverse-shear
transform. -/
theorem chartSolution_oppBlockSum_iff_upper {m n : ℕ}
    (u v w : Equiv.Perm (Fin m)) (U V W : Equiv.Perm (Fin n))
    (T : Matrix (Fin (m + n)) (Fin (m + n)) K)
    (hT : ∀ i j, i < j → T i j = 0) (hD : ∀ i, T i i ≠ 0) :
    let a : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm u U
    let a' : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm v V
    let z : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm w W
    ∀ (_hz : (permutationCoxeterSystem (m + n)).BruhatLE z a)
      (_hz' : (permutationCoxeterSystem (m + n)).BruhatLE z a')
      (q : Fin (numParams a a' z) → K),
    let S := shearXInv a z (xPart (paramCount a z) q) * T *
      shearX a' z (yPart (paramCount a z) q)
    let S₁ := S.submatrix (fun i : Fin m => Fin.addNat i n) (fun j : Fin m => Fin.addNat j n)
    let S₂ := S.submatrix (Fin.castLE (Nat.le_add_left n m)) (Fin.castLE (Nat.le_add_left n m))
    ChartSolution a a' z T q ↔ (∀ i, q i ≠ 0) ∧
      (∀ i j : Fin m, j < i →
        S₁ (((Fin.revPerm : Equiv.Perm (Fin m)) * w) i)
          (((Fin.revPerm : Equiv.Perm (Fin m)) * w) j) = 0) ∧
      (∀ i j : Fin n, j < i →
        S₂ (((Fin.revPerm : Equiv.Perm (Fin n)) * W) i)
          (((Fin.revPerm : Equiv.Perm (Fin n)) * W) j) = 0) := by
  intro a a' z hz hz' q S S₁ S₂
  have hS : ∀ i j, i < j → S i j = 0 :=
    lower_mul (lower_mul (isLowerUni_shearXInv hz _).1 hT) (isLowerUni_shearX hz' _).1
  have hChart : ChartSolution a a' z T q ↔ (∀ i, q i ≠ 0) ∧
      ∀ i j, j < i → S (z i) (z j) = 0 := chartSolution_iff_inverseShear_upper hz hz' hT hD q
  exact hChart.trans (and_congr Iff.rfl (opposite_blockSum_upper_iff w W S hS))

end Counting
