module

public import SchubertCounting.Paper.CountingFPOptRectRead
public import SchubertCounting.Paper.CountingFPOptColumnBasis

/-!
# Selecting the input columns of a linear system

Only the input block changes when columns are retained, permuted, or replaced by zeros.
The square and output blocks are reused verbatim.
-/

@[expose] public section

namespace Counting.OptFP

open Complexity FPLinearAlgebra LinearProgramming Matrix Module SkewFields SkewFP FPNormRank

variable {k : Type*} [Field k] {g m p q u : ℕ}

/-- Select system input columns, writing a zero column at a missing index. -/
def pickInputSys (S : LinSystem k (Fin g) (Fin m) (Fin q) (Fin p))
    (idx : Fin u → Option (Fin q)) : LinSystem k (Fin g) (Fin m) (Fin u) (Fin p) :=
  ⟨S.Q₀, S.Qℓ, Matrix.of (fun i j => (idx j).elim 0 (S.B i)), S.C⟩

/-- The selected system produces the indicated columns or zeros. -/
theorem pickInputSys_output (S : LinSystem k (Fin g) (Fin m) (Fin q) (Fin p))
    (idx : Fin u → Option (Fin q)) (a : Fin g → ℤ)
    (Qi : Matrix (Fin m) (Fin m) (SeriesField k (Fin g) a)) :
    (pickInputSys S idx).outMat a * Qi * (pickInputSys S idx).inMat a =
      Matrix.of (fun i j => (idx j).elim 0 ((S.outMat a * Qi * S.inMat a) i)) := by
  refine Matrix.ext fun i j => ?_
  cases h : idx j with
  | none =>
    simp [Matrix.mul_apply, LinSystem.inMat, pickInputSys, h]
  | some c =>
    simp only [Matrix.mul_apply, LinSystem.inMat, LinSystem.outMat, pickInputSys,
      Matrix.map_apply, Matrix.of_apply, h, Option.elim_some]

/-- Replacing columns outside a prefix by zeros leaves exactly the prefix span. -/
theorem range_masked_cols {D : Type*} [DivisionRing D] (A : Matrix (Fin p) (Fin q) D) (t : ℕ) :
    LinearMap.range (mulVecRight (Matrix.of fun i j => if j.val < t then A i j else 0)) =
      colPrefixSpan A t := by
  rw [range_mulVecRight_eq_span, colPrefixSpan]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro z ⟨j, rfl⟩
    by_cases h : j.val < t
    · refine Submodule.subset_span ⟨j, h, ?_⟩
      funext i
      change A i j = (if j.val < t then A i j else 0)
      rw [ite_eq_left h]
    · change (fun i => if j.val < t then A i j else 0) ∈ _
      simp only [h, ite_false]
      exact Submodule.zero_mem _
  · refine Submodule.span_le.mpr ?_
    rintro z ⟨j, hj, rfl⟩
    refine Submodule.subset_span ⟨j, ?_⟩
    funext i
    change (if j.val < t then A i j else 0) = A i j
    rw [ite_eq_left (show j.val < t from hj)]

/-- Read one bordered entry when input columns have been selected. The value `q` marks
an unused input index. -/
def pickInputBorderS (F : FieldCode) (z x : List Bool) (idx : ℕ → ℕ)
    (m p q l i j : ℕ) : List Bool :=
  if j < m then rectBorderRead F z x m p q l i j
  else if idx (j - m) < q then rectBorderRead F z x m p q l i (m + idx (j - m))
  else F.zero z

/-- Write the system code with the indicated input columns. -/
def pickInputSysCode (F : FieldCode) (z x : List Bool) (idx : ℕ → ℕ) (g m p q u : ℕ) :
    List Bool :=
  let R := (m + p) * (m + u)
  (List.range ((2 * g + 1) * R)).flatMap fun v =>
    pickInputBorderS F z x idx m p q (v / R) (v % R / (m + u)) (v % R % (m + u))

/-- Writing the complete code with selected input columns is polynomial-time. -/
theorem pickInputSysCode_FP {F : FieldCode} {Z X : List Bool → List Bool}
    {Idx : List Bool → ℕ → ℕ} {G M P Q U : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hG : UnaryFn G) (hM : UnaryFn M) (hP : UnaryFn P)
    (hQ : UnaryFn Q) (hU : UnaryFn U)
    (hIdx : ∀ {J}, UnaryFn J → UnaryFn fun w => Idx (pairFst w) (J w)) :
    (fun w => pickInputSysCode F (Z w) (X w) (Idx w) (G w) (M w) (P w) (Q w) (U w)) ∈ FP := by
  have hR := (hM.add hP).mul (hM.add hU)
  have hV := UnaryFn.idx.mod hR.lift
  have hI := hV.div (hM.add hU).lift
  have hJ := hV.mod (hM.add hU).lift
  have hL := UnaryFn.idx.div hR.lift
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hX' := mem_FP_comp pairFst_mem_FP hX
  have hJ' := hIdx (hJ.sub hM.lift)
  apply flatMap_range_mem_FP' ((((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)).mul hR)
  exact FPPred.ite_mem_FP (FPPred.lt hJ hM.lift)
    (rectBorderRead_FP hZ' hX' hM.lift hP.lift hQ.lift hL hI hJ)
    (FPPred.ite_mem_FP (FPPred.lt hJ' hQ.lift)
      (rectBorderRead_FP hZ' hX' hM.lift hP.lift hQ.lift hL hI (hM.lift.add hJ'))
      (F.zero_FP' hZ'))

end Counting.OptFP

