module

public import SchubertCounting.Paper.CountingFPOptLayerZero
public import SchubertCounting.Paper.CountingFPOrderQuery

/-!
# Coding consecutive Laurent coefficients in the zero-cost field

Build the leveled system from the weighted canonical code, and read its output in canonical
form at zero costs. This gives an ordinary free skew-field coefficient for the window.
-/

@[expose] public section

namespace Counting.OptFP

open Complexity LinearProgramming FPLinearAlgebra SkewFP SkewFields CostChange

variable {F : FieldCode} {G D : List Bool → ℕ} (O : CanonOps F G D)

/-- Code of a coefficient at a unary offset above the nonzero series' least primary value. -/
def coeffCanonS (z A X : List Bool) (W T L d : ℕ) : List Bool :=
  let j := firstTermS F z X (G z) T
  let m := canonWeightS W (G z) T A X j
  let σ := layerSystemS F z W (G z) T L A X m
  O.outputEntryS z σ (uval X * (L + 1)) 1 (L + 1) 0 d

/-- Reading the coefficient at a given offset takes polynomial time. -/
theorem coeffCanonS_FP (hG : UnaryFn G) (hD : UnaryFn D)
    {Z A X : List Bool → List Bool} {W T L I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hA : A ∈ FP) (hX : X ∈ FP) (hW : UnaryFn W)
    (hT : UnaryFn T) (hL : UnaryFn L) (hI : UnaryFn I) :
    (fun q => coeffCanonS O (Z q) (A q) (X q) (W q) (T q) (L q) (I q)) ∈ FP := by
  have hG' := hG.comp hZ
  have hj := firstTermS_unary (F := F) hZ hX hG' hT
  have hm := canonWeightS_FP hW hG' hT hj hA hX
  have hsys := layerSystemS_FP F hZ hA hX hm hW hG' hT hL
  have hLevels := hL.add (UnaryFn.const 1)
  exact O.outputEntryS_FP hG hD hZ hsys ((uval_unary hX).mul hLevels) (UnaryFn.const 1)
    hLevels (UnaryFn.const 0) hI

/-- The decoded output is exactly the coefficient of the regraded series. -/
theorem coeffCanonS_spec {z : List Bool} {W T L : ℕ} (a : Fin (G z) → ℤ)
    (X : CanonData (Fin (G z) × Bool) (F.K z)) (f : SeriesField (F.K z) (Fin (G z)) a)
    (hf : IsCanonOf a X f) (hX : X.dim ≤ T) {j : Fin X.dim} (hj : firstTerm X.rep.term = some j)
    (hfit : LayerFits W a X (wordPot a X.words j) L)
    (hwidth : widthD (G z) (X.dim * (L + 1) + 1) ≤ D z)
    (d : Fin (L + 1)) :
    ∃ B, B.dim ≤ D z ∧ IsCanonOf 0 B (coeffL (regrade a f) (wordPot a X.words j + d.val)) ∧
      coeffCanonS O z (vecStr W (padVec a) (G z)) (canonCode F z (G z) T X) W T L d =
        canonCode F z (G z) (D z) B := by
  have hw (i : Fin X.dim) : (X.words i).length ≤ T := (hf.word_length_lt i).le.trans hX
  simp only [coeffCanonS, firstTermS_some X hX hj]
  rw [canonWeightS_code a X hX j (hw j),
    layerSystemS_eq a X hX hw (wordPot a X.words j) hfit, uval_canonCode X hX]
  obtain ⟨Qi, h₁, h₂, hout⟩ := layerSysFin_zero_out (L := L) a X f hf hj
  obtain ⟨B, hB, hcan, hcode⟩ :=
    O.outputEntryS_eq (layerSysFin a X (wordPot a X.words j) L) hwidth h₁ h₂ (0 : Fin 1) d
  have hOut := congrArg (fun s : SeriesField (F.K z) (Fin (G z)) 0 => IsCanonOf 0 B s) (hout d)
  exact ⟨B, hB, hOut.mp hcan, hcode⟩

end Counting.OptFP
