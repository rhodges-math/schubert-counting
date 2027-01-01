module

public import SchubertCounting.Paper.CountingFPOptLayerCode

/-!
# Looking up a Laurent coefficient in a finite window

The encoded target degree includes any external row or column shift. Zero series and
degrees below the first nonzero coefficient use a canonical zero. For other entries,
only a unary offset above the least primary value is sent to the leveled system.
-/

@[expose] public section

namespace Counting.OptFP

open Complexity LinearProgramming FPLinearAlgebra SkewFP SkewFields CostChange

variable {F : FieldCode} {G D : List Bool → ℕ} (O : CanonOps F G D)

/-- A scalar constant as a canonical code over the zero-cost series field. -/
def scalarCanonS (z c : List Bool) : List Bool := O.affS z c fun _ => F.zero z

/-- Canonical codes of field constants are produced in polynomial time. -/
theorem scalarCanonS_FP (hG : UnaryFn G) (hD : UnaryFn D) {Z C : List Bool → List Bool}
    (hZ : Z ∈ FP) (hC : C ∈ FP) : (fun q => scalarCanonS O (Z q) (C q)) ∈ FP :=
  O.affS_FP hG hD hZ hC (mem_FP_comp (mem_FP_comp pairFst_mem_FP hZ) F.zero_FP)

/-- The output canonical code of a scalar constant represents that constant. -/
theorem scalarCanonS_spec (z : List Bool) (hD : 2 ≤ D z) (c : F.K z) :
    ∃ B, B.dim ≤ D z ∧ IsCanonOf 0 B (algebraMap (F.K z) (SeriesField (F.K z) (Fin (G z)) 0) c) ∧
      scalarCanonS O z (F.enc z c) = canonCode F z (G z) (D z) B := by
  obtain ⟨B, hB, hcode⟩ := O.affS_spec z hD c (fun _ => 0) (cs := fun _ => F.zero z)
    (fun _ _ => F.zero_eq z)
  have hDim : B.dim ≤ D z :=
    hB.dim_le_of (by
      rw [wordCoeff_affSeries]
      exact (LinRep.hankelRank_eval_le (affRep c (0 : Fin (G z) × Bool → F.K z))).trans
        (by simp only [Fintype.card_fin]; exact_mod_cast hD))
  have hAff : affSeries (0 : Fin (G z) → ℤ) c (fun _ => 0) =
      algebraMap (F.K z) (SeriesField (F.K z) (Fin (G z)) 0) c := by simp [affSeries]
  have hcan : IsCanonOf (0 : Fin (G z) → ℤ) B (affSeries 0 c (fun _ => 0)) := hB
  exact ⟨B, hDim, hAff ▸ hcan, hcode⟩

/-- The value of the binary word `w`, capped at `L + 1`. -/
def layerOffset (L : ℕ) (w : List Bool) : ℕ := min (binValLE w) (L + 1)

/-- Look up a coefficient at a signed target degree. For nonzero coefficients given by the
layer system the target lies at most L degrees after the first nonzero term. -/
def coeffAtS (z A X Tgt : List Bool) (W T L : ℕ) : List Bool :=
  let j := firstTermS F z X (G z) T
  if j < uval X then
    let δ := wsub Tgt (canonWeightS W (G z) T A X j)
    let d := layerOffset L δ
    if msb δ = false ∧ d ≤ L then coeffCanonS O z A X W T L d
    else scalarCanonS O z (F.zero z)
  else scalarCanonS O z (F.zero z)

private theorem natVal_word_of_nonneg {W : ℕ} {x : ℤ} (hFits : Fits W x) (hx : 0 ≤ x) :
    binValLE (word W x) = x.toNat := by
  have hmsb : msb (word W x) = false := by
    rw [msb_word hFits, decide_eq_false_iff_not]
    exact not_lt.mpr hx
  have h := wordInt_word hFits
  rw [wordInt, hmsb] at h
  simp only [Bool.false_eq_true, ite_false] at h
  exact congrArg Int.toNat h

end Counting.OptFP
