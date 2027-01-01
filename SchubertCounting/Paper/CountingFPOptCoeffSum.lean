module

public import SchubertCounting.Paper.CountingFPOptCoeffAt

/-!
# Summing the coefficients of a trial entry

Each entry of the rational return factor is a sum over the finite coefficient window.
Add on canonical codes using two differences, with a fixed state width. The width bound
grows linearly with the number of summands and their individual canonical dimensions.
-/

@[expose] public section

namespace Counting.OptFP

open Complexity LinearProgramming FPLinearAlgebra SkewFP SkewFields Matrix

variable {F : FieldCode} {G D : List Bool → ℕ} (O : CanonOps F G D)

/-- Code width of a scalar canonical entry, as a unary polynomial-time number. -/
theorem canonW_unary {Z : List Bool → List Bool} {T R : List Bool → ℕ}
    (hZ : Z ∈ FP) (hT : UnaryFn T) (hR : UnaryFn R) :
    UnaryFn fun z => canonW F (Z z) (T z) (R z) :=
  (termOff_unary (F := F) hZ hT hR).add (hR.mul (F.w_unary.comp hZ))

/-- One step of the coded coefficient sum: add the `i`-th coefficient of `C` to the accumulator. -/
def coeffSumStep (z C : List Bool) (i : ℕ) (acc : List Bool) : List Bool :=
  let w := canonW F z (G z) (D z)
  let c := blockOf w C i
  fitTo w (O.subS z acc (O.subS z (scalarCanonS O z (F.zero z)) c))

/-- Add a list of canonical coefficients in the zero-cost field. -/
def coeffSumS (z C : List Bool) (n : ℕ) : List Bool :=
  loopN (coeffSumStep O z C) n
    (fitTo (canonW F z (G z) (D z)) (scalarCanonS O z (F.zero z)))

/-- The length-preserving coefficient sum is polynomial-time. -/
theorem coeffSumS_FP (hG : UnaryFn G) (hD : UnaryFn D)
    {Z C : List Bool → List Bool} {N : List Bool → ℕ} (hZ : Z ∈ FP) (hC : C ∈ FP) (hN : UnaryFn N) :
    (fun q => coeffSumS O (Z q) (C q) (N q)) ∈ FP := by
  let S := fun q => coeffSumStep O (Z q) (C q)
  have hWidth := canonW_unary (F := F) hZ (hG.comp hZ) (hD.comp hZ)
  have hZero := scalarCanonS_FP O hG hD hZ (mem_FP_comp hZ F.zero_FP)
  have hZ' := mem_FP_comp ctx₂_mem_FP hZ
  have hC' := mem_FP_comp ctx₂_mem_FP hC
  have hZero' := mem_FP_comp ctx₂_mem_FP hZero
  have hWidth' := hWidth.comp ctx₂_mem_FP
  have hc := blockOf_mem_FP hWidth' hC' UnaryFn.index
  have hAcc := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hStep : (fun q => S (pairFst (pairFst q)) (pairSnd q).length (pairSnd (pairFst q))) ∈ FP :=
    fitTo_mem_FP hWidth' (O.subS_FP hG hD hZ' hAcc (O.subS_FP hG hD hZ' hZero' hc))
  exact loopN_mem_FP hStep (fitTo_mem_FP hWidth hZero) hN hWidth
    (fun _ _ _ _ => length_fitTo _ _) (fun _ => length_fitTo _ _)

private theorem rank_diff_of_canons {z : List Bool} {X Y : CanonData (Fin (G z) × Bool) (F.K z)}
    {x y : SeriesField (F.K z) (Fin (G z)) 0}
    (hx : IsCanonOf 0 X x) (hy : IsCanonOf 0 Y y) :
    hankelRank (wco F z (G z) (x - y)) ≤ (X.dim + Y.dim : ℕ) := by
  rw [wco, wordCoeff_diff_rep 0 hx.eval hy.eval]
  exact (LinRep.hankelRank_eval_le _).trans (by simp)

/-- The sum of the coded coefficients is returned in canonical form. A cap R on the
dimensions of the summands gives sufficient output width 2 + (R + 2) n. -/
theorem coeffSumS_spec {z C : List Bool} {n R : ℕ} (hD : 2 + (R + 2) * n ≤ D z)
    (X : ℕ → CanonData (Fin (G z) × Bool) (F.K z))
    (x : ℕ → SeriesField (F.K z) (Fin (G z)) 0)
    (hX : ∀ i < n, (X i).dim ≤ R ∧ IsCanonOf 0 (X i) (x i) ∧
      blockOf (canonW F z (G z) (D z)) C i = canonCode F z (G z) (D z) (X i)) :
    ∃ B, B.dim ≤ 2 + (R + 2) * n ∧ IsCanonOf 0 B (∑ i ∈ Finset.range n, x i) ∧
      coeffSumS O z C n = canonCode F z (G z) (D z) B := by
  have h2 : 2 ≤ D z := by omega
  obtain ⟨Bz, -, h0Can, h0Code⟩ := scalarCanonS_spec O z h2 (0 : F.K z)
  simp only [map_zero] at h0Can
  rw [← F.zero_eq z] at h0Code
  have h0Dim : Bz.dim ≤ 2 := h0Can.dim_le_of (by
    have e : (0 : SeriesField (F.K z) (Fin (G z)) 0) = affSeries 0 0 0 := by simp [affSeries]
    rw [e, wordCoeff_affSeries]
    exact (LinRep.hankelRank_eval_le (affRep 0 (0 : Fin (G z) × Bool → F.K z))).trans
      (by simp))
  let w := canonW F z (G z) (D z)
  let init := fitTo w (scalarCanonS O z (F.zero z))
  have hInit : init = canonCode F z (G z) (D z) Bz := by
    dsimp only [init]
    rw [h0Code, fitTo_of_length (length_canonCode Bz (h0Dim.trans h2))]
  have hInd : ∀ k ≤ n, ∃ B, B.dim ≤ 2 + (R + 2) * k ∧
      IsCanonOf 0 B (∑ i ∈ Finset.range k, x i) ∧
      loopN (coeffSumStep O z C) k init = canonCode F z (G z) (D z) B := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Bz, by simpa using h0Dim, ?_, hInit⟩
      simpa using h0Can
    | succ k ih =>
      intro hk
      have hi : k < n := by omega
      have hBound : 2 + (R + 2) * (k + 1) ≤ D z :=
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _).trans hD
      obtain ⟨B, hB, hCan, hCode⟩ := ih (by omega)
      obtain ⟨hxD, hxCan, hxCode⟩ := hX k hi
      have hCap : R + 2 ≤ D z := by rw [Nat.mul_succ] at hBound; omega
      have hnD : Bz.dim + (X k).dim ≤ R + 2 := by omega
      have hnD' : ((Bz.dim + (X k).dim : ℕ) : Cardinal) ≤ ((R + 2 : ℕ) : Cardinal) :=
        by exact_mod_cast hnD
      have hNegRank := (rank_diff_of_canons h0Can hxCan).trans hnD'
      obtain ⟨J, hNegCan, hNegCode⟩ := O.subS_spec z h0Can hxCan (h0Dim.trans h2)
        (hxD.trans (by omega)) (hNegRank.trans (by exact_mod_cast hCap))
      have hJ : J.dim ≤ R + 2 := hNegCan.dim_le_of hNegRank
      rw [Nat.mul_succ] at hBound
      have hDim : B.dim + J.dim ≤ D z := by omega
      have hStepRank := rank_diff_of_canons hCan hNegCan
      obtain ⟨B', hCan', hCode'⟩ := O.subS_spec z hCan hNegCan (by omega) (hJ.trans hCap)
        (hStepRank.trans (by exact_mod_cast hDim))
      have hB' : B'.dim ≤ B.dim + J.dim := hCan'.dim_le_of (by exact_mod_cast hStepRank)
      refine ⟨B', by rw [Nat.mul_succ]; omega, ?_, ?_⟩
      · have he : (∑ i ∈ Finset.range k, x i) - (0 - x k) =
            ∑ i ∈ Finset.range (k + 1), x i := by
          rw [Finset.sum_range_succ, zero_sub, sub_neg_eq_add]
        exact (congrArg (fun u => IsCanonOf (0 : Fin (G z) → ℤ) B' u) he).mp hCan'
      · rw [loopN_succ, coeffSumStep]
        dsimp only
        rw [hCode, hxCode, h0Code, hNegCode, hCode',
          fitTo_of_length (length_canonCode B' (hB'.trans hDim))]
  exact hInd n le_rfl

end Counting.OptFP
