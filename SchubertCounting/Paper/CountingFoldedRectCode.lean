module

public import SchubertCounting.Paper.CountingFoldedRowData
public import SchubertCounting.Paper.CountingFPLeadingInterp
public import SchubertCounting.Paper.CountingFPCanonMatrix
public import Mathlib.Algebra.Polynomial.OfFn

/-! # Binary interpolation for the fixed rectangular substitutions -/

@[expose] public section

namespace Counting

open Complexity LinearProgramming FPLinearAlgebra FPPolynomials Polynomial Matrix SkewFP

variable (F : FieldCode)

/-- Codes of the input nodes followed by the selected private nodes. -/
def foldedNodeCode (z γ : List Bool) (b h f : ℕ) : List Bool :=
  (List.range (b + h)).flatMap fun j =>
    LeadingCode.powS F z γ (if j < b then j else b + (f + 1) * h + (j - b))

/-- Codes of the unit input column and its zero private data. -/
def foldedDataCode (z : List Bool) (b h q : ℕ) : List Bool :=
  (List.range (b + h)).flatMap fun j => CanonFP.diagEntryS F z j q

/-- One output entry of the rectangular test, computed by interpolation and evaluation. -/
def foldedRectEntryCode (z γ : List Bool) (b h f p q : ℕ) : List Bool :=
  let c := LeadingCode.interpS F z (b + h) (foldedNodeCode F z γ b h f)
    (foldedDataCode F z b h q)
  F.sumC z (fun j => F.mul z (F.blk z c j) (LeadingCode.powS F z γ ((b + p) * j))) (b + h)

private theorem foldedNodeCode_FP {Z G : List Bool → List Bool} {B H I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hG : G ∈ FP) (hB : UnaryFn B) (hH : UnaryFn H) (hI : UnaryFn I) :
    (fun q => foldedNodeCode F (Z q) (G q) (B q) (H q) (I q)) ∈ FP := by
  let e := UnaryFn.idx
  let b := hB.lift
  have hExp := UnaryFn.ite (FPPred.lt e b) e
    ((b.add ((hI.lift.add (UnaryFn.const 1)).mul hH.lift)).add (e.sub b))
  exact flatMap_range_mem_FP' (hB.add hH)
    (LeadingCode.powS_FP F (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hG) hExp)

private theorem foldedDataCode_FP {Z : List Bool → List Bool} {B H J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hB : UnaryFn B) (hH : UnaryFn H) (hJ : UnaryFn J) :
    (fun q => foldedDataCode F (Z q) (B q) (H q) (J q)) ∈ FP :=
  flatMap_range_mem_FP' (hB.add hH)
    (CanonFP.diagEntryS_FP (F := F) (mem_FP_comp pairFst_mem_FP hZ) UnaryFn.idx hJ.lift)

/-- Every rectangular entry is computed in polynomial bit time. -/
theorem foldedRectEntryCode_FP {Z G : List Bool → List Bool} {B H I P J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hG : G ∈ FP) (hB : UnaryFn B) (hH : UnaryFn H)
    (hI : UnaryFn I) (hP : UnaryFn P) (hJ : UnaryFn J) :
    (fun q => foldedRectEntryCode F (Z q) (G q) (B q) (H q) (I q) (P q) (J q)) ∈ FP := by
  have hC := LeadingCode.interpS_FP F hZ (foldedNodeCode_FP F hZ hG hB hH hI)
    (foldedDataCode_FP F hZ hB hH hJ) (hB.add hH)
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hCoeff := F.blk_FP hZ' (mem_FP_comp pairFst_mem_FP hC) UnaryFn.idx
  have hX := LeadingCode.powS_FP F hZ' (mem_FP_comp pairFst_mem_FP hG)
    ((hB.add hP).lift.mul UnaryFn.idx)
  exact F.sumC_FP hZ (hB.add hH) (F.mul_FP hZ' hCoeff hX)

private theorem foldedOfFn_eval {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (c : Fin n → K) (x : K) : (Polynomial.ofFn n c).eval x = foldedEval x c := by
  rw [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
  simp [foldedEval, mul_comm]

/-- The binary interpolation produces exactly the prescribed rectangular substitution. -/
theorem foldedRectEntryCode_enc (z : List Bool) (γ : F.K z) {b h l : ℕ}
    (hγ : b + (l + 1) * h ≤ orderOf γ) (f : Fin l) (p : Fin h) (q : Fin b) :
    foldedRectEntryCode F z (F.enc z γ) b h f.val p.val q.val =
      F.enc z (foldedRectFamily γ f p q) := by
  let X := Fin.append (foldedNodes γ 0 b) (foldedNodes γ (b + f.succ.val * h) h)
  let v : Fin b → F.K z := Pi.single q 1
  let c := foldedCoeffs (foldedNodes γ 0 b) (foldedNodes γ (b + f.succ.val * h) h) v
  let P := Polynomial.ofFn (b + h) c
  let xs (j : ℕ) := γ ^ (if j < b then j else b + (f.val + 1) * h + (j - b))
  have hX (j : Fin (b + h)) : xs j.val = X j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [xs, X, foldedNodes, i.isLt]
    · have hi : ¬ b + i.val < b := by omega
      simp [xs, X, foldedNodes, hi]
  have hv (j : Fin (b + h)) : (if j.val = q.val then 1 else 0) =
      Fin.append v (fun _ : Fin h => 0) j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · by_cases he : i = q
      · subst i; simp [v]
      · simp [v, he, show i.val ≠ q.val from fun h => he (Fin.ext h)]
    · have he : b + i.val ≠ q.val := by have := q.isLt; omega
      simp [he]
  have hInputs := foldedCoeffs_sample (foldedNodes γ 0 b) (foldedNodes γ (b + f.succ.val * h) h)
    (foldedBandInterp_inj γ hγ f.succ) v
  have hY (j : Fin (b + h)) : P.eval (xs j.val) = (if j.val = q.val then 1 else 0) := by
    rw [hX]
    change (Polynomial.ofFn (b + h) c).eval (X j) = _
    rw [foldedOfFn_eval]
    exact (congrFun hInputs j).trans (hv j).symm
  have hNodes : foldedNodeCode F z (F.enc z γ) b h f.val = F.vecEnc z xs (b + h) := by
    unfold foldedNodeCode FieldCode.vecEnc
    exact List.flatMap_congr fun j _ => LeadingCode.powS_enc F z γ _
  have hData : foldedDataCode F z b h q.val = F.vecEnc z (fun j => P.eval (xs j)) (b + h) := by
    unfold foldedDataCode FieldCode.vecEnc
    refine List.flatMap_congr fun j hj => ?_
    have he : P.eval (xs j) = (if j = q.val then 1 else 0) := hY ⟨j, List.mem_range.mp hj⟩
    change CanonFP.diagEntryS F z j q.val = F.enc z (P.eval (xs j))
    rw [he]
    simp [CanonFP.diagEntryS, F.one_eq, F.zero_eq, apply_ite (F.enc z)]
  have hPol : LeadingCode.interpS F z (b + h) (F.vecEnc z xs (b + h))
      (F.vecEnc z (fun j => P.eval (xs j)) (b + h)) = polyEnc F z P (b + h) := by
    refine LeadingCode.interpS_poly F ?_ (Polynomial.ofFn_natDegree_lt ?_ c)
    · intro i j he
      apply foldedBandInterp_inj γ hγ f.succ
      change X i = X j
      rwa [← hX i, ← hX j]
    · have := q.isLt
      omega
  have hEval : foldedRectFamily γ f p q = foldedEval (foldedNodes γ b h p) c := by
    have he := congrFun (foldedRect_mulVec (foldedNodes γ 0 b)
      (foldedNodes γ (b + f.succ.val * h) h) (foldedNodes γ b h) v) p
    simpa [foldedRectFamily, c, v, Matrix.mulVec, dotProduct, Pi.single_apply] using he
  rw [foldedRectEntryCode]
  dsimp only
  rw [hNodes, hData, hPol, hEval, foldedEval]
  apply CanonFP.sumC_fin
  intro j
  have hcj : P.coeff j.val = c j := Polynomial.ofFn_coeff_eq_val_of_lt c j.isLt
  rw [blk_polyEnc j.isLt, LeadingCode.powS_enc, F.mul_enc, hcj]
  simp [foldedNodes, ← pow_mul, mul_comm]

end Counting
