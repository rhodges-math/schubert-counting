module

public import SchubertCounting.Paper.CountingFPOptEchelonRank
public import SchubertCounting.Paper.CountingFPSkewRank

/-!
# Realizing prefix rank queries by the original bordered system

Keep the given system square and input map. Zero the rows of the output map after the
prefix. On the bordered code this masks blocks past the row cutoff in each coefficient
matrix, so the ranks are computed by the rank algorithm for systems affine in the signed letters
with the original system dimensions.
-/

@[expose] public section

namespace Counting.OptFP

open Complexity FPLinearAlgebra LinearProgramming Matrix SkewFields SkewFP

/-- The same linear system with output rows after the prefix set to zero. -/
def rowPrefixSys {K ι : Type*} [Field K] {m p q : ℕ}
    (sys : LinSystem K ι (Fin m) (Fin q) (Fin p)) (t : ℕ) :
    LinSystem K ι (Fin m) (Fin q) (Fin p) :=
  { sys with C := rowPrefix sys.C t }

/-- The prefix system has the required truncated output. -/
theorem rowPrefixSys_output {K : Type*} [Field K] {g m p q : ℕ}
    (sys : LinSystem K (Fin g) (Fin m) (Fin q) (Fin p)) (t : ℕ) (a : Fin g → ℤ)
    (Qi : Matrix (Fin m) (Fin m) (SeriesField K (Fin g) a)) :
    (rowPrefixSys sys t).outMat a * Qi * (rowPrefixSys sys t).inMat a =
      rowPrefix (sys.outMat a * Qi * sys.inMat a) t := by
  ext i j
  by_cases hi : i.val < t
  · simp [Matrix.mul_apply, LinSystem.outMat, LinSystem.inMat, rowPrefixSys, rowPrefix, hi]
  · simp [Matrix.mul_apply, LinSystem.outMat, rowPrefixSys, rowPrefix, hi]

/-- Copy the bordered system code, masking the unused output rows in each letter block. -/
def rowPrefixSysCode (F : FieldCode) (z σ : List Bool) (g m p q t : ℕ) : List Bool :=
  let c := m + q
  let area := (m + p) * c
  (List.range ((2 * g + 1) * area)).flatMap fun v =>
    if v % area / c < m + t then blockOf (F.w z) σ v else F.zero z

/-- The masked code is built in polynomial time. -/
theorem rowPrefixSysCode_FP (F : FieldCode) {Z S : List Bool → List Bool}
    {G M P Q T : List Bool → ℕ} (hZ : Z ∈ FP) (hS : S ∈ FP)
    (hG : UnaryFn G) (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q) (hT : UnaryFn T) :
    (fun w => rowPrefixSysCode F (Z w) (S w) (G w) (M w) (P w) (Q w) (T w)) ∈ FP := by
  have hc := hM.add hQ
  have ha := (hM.add hP).mul hc
  have hb := (((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)).mul ha
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  exact flatMap_range_mem_FP' hb (FPPred.ite_mem_FP
    (FPPred.lt ((UnaryFn.index.mod ha.lift).div hc.lift) (hM.add hT).lift)
    (blockOf_mem_FP (F.w_unary.comp hZ') (mem_FP_comp pairFst_mem_FP hS) UnaryFn.index)
    (mem_FP_comp hZ' F.zero_FP))

private theorem bordAt_rowPrefixSys (F : FieldCode) {z : List Bool} {g m p q : ℕ}
    (sys : LinSystem (F.K z) (Fin g) (Fin m) (Fin q) (Fin p)) (t l : ℕ)
    {i j : ℕ} (hi : i < m + p) (hj : j < m + q) :
    bordAt F z (rowPrefixSys sys t) l i j =
      if i < m + t then bordAt F z sys l i j else 0 := by
  have hvalid : i < m + p ∧ j < m + q := ⟨hi, hj⟩
  simp only [bordAt, dite_eq_left hvalid]
  by_cases hm : i < m
  · have ht : i < m + t := by omega
    rw [ite_eq_left ht, finSumFinEquiv_symm_mk, dite_eq_left hm]
    split_ifs <;> cases finSumFinEquiv.symm (⟨j, hj⟩ : Fin (m + q)) <;> rfl
  · rw [finSumFinEquiv_symm_mk, dite_eq_right hm]
    have ht : i - m < t ↔ i < m + t := by omega
    split_ifs
    all_goals cases finSumFinEquiv.symm (⟨j, hj⟩ : Fin (m + q)) <;>
      simp_all [LinSystem.bord₀, LinSystem.bordℓ, rowPrefixSys, rowPrefix]

/-- Masking the code realizes the prefix system. -/
theorem rowPrefixSysCode_eq (F : FieldCode) {z : List Bool} {g m p q : ℕ}
    (sys : LinSystem (F.K z) (Fin g) (Fin m) (Fin q) (Fin p)) (t : ℕ) :
    rowPrefixSysCode F z (sysCode F z sys) g m p q t = sysCode F z (rowPrefixSys sys t) := by
  conv_rhs => unfold sysCode
  unfold rowPrefixSysCode
  refine flatMap_range_congr fun v hv => ?_
  let area := (m + p) * (m + q)
  have hl : v / area < 2 * g + 1 := div_lt_of_lt_mul' hv
  have ht : v % area < area := mod_lt_of_lt_mul' hv
  have hi : v % area / (m + q) < m + p := div_lt_of_lt_mul' ht
  have hj : v % area % (m + q) < m + q := mod_lt_of_lt_mul' ht
  have hblock := blockOf_sysCode sys hl ht
  have hv' : v / area * area + v % area = v := by rw [Nat.mul_comm, Nat.div_add_mod]
  rw [hv'] at hblock
  change (if v % area / (m + q) < m + t then blockOf (F.w z) (sysCode F z sys) v
    else F.zero z) = _
  rw [hblock, bordAt_rowPrefixSys F sys t _ hi hj]
  split_ifs
  · rfl
  · exact F.zero_eq z

end Counting.OptFP
