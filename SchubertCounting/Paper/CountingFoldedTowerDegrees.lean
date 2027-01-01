module

public import SchubertCounting.Paper.CountingFoldedTupleProgram
public import SchubertCounting.Paper.CountingFoldedLastStep

/-! # Exact degrees and the fixed scalar choices in the coded tower -/

@[expose] public section

namespace Counting.FoldedTupleShape

open FPFields Module

variable (R : FoldedTupleShape)

/-- The working field has dimension the working degree times the base dimension. -/
theorem working_dim (z : List Bool) : R.working.dim z = R.workingDegree z * R.base.dim z := by
  change max 1 (R.workingDegree z) * R.base.dim z = _
  rw [max_eq_right (foldedBinaryWorkingDegree_pos _ _ _)]

/-- The penultimate conjugation field has dimension its degree times the working dimension. -/
theorem preConjugate_dim (z : List Bool) :
    R.preConjugate.dim z = R.preConjugateDegree z * R.working.dim z := by
  change max 1 (R.preConjugateDegree z) * R.working.dim z = _
  rw [max_eq_right (show 1 ≤ R.preConjugateDegree z from Nat.one_le_pow _ _ (by decide))]

/-- The conjugation field is a quadratic extension of the penultimate one. -/
theorem conjugate_dim (z : List Bool) : R.conjugate.dim z = 2 * R.preConjugate.dim z := rfl

/-- The penultimate wrapping field has dimension its degree times the conjugation dimension. -/
theorem preWrap_dim (z : List Bool) :
    R.preWrap.dim z = R.preWrapDegree z * R.conjugate.dim z := by
  change max 1 (R.preWrapDegree z) * R.conjugate.dim z = _
  rw [max_eq_right (show 1 ≤ R.preWrapDegree z from Nat.one_le_pow _ _ (by decide))]

/-- The wrapping field is a quadratic extension of the penultimate one. -/
theorem wrap_dim (z : List Bool) : R.wrap.dim z = 2 * R.preWrap.dim z := rfl

/-- Over the working field, the conjugation field has degree the cycle length. -/
theorem conjugate_dim_over_working {z : List Bool} (hs : 0 < R.sizeBound z) :
    R.conjugate.dim z = R.cycle z * R.working.dim z := by
  have hc : R.cycle z = 2 ^ (R.preConjugateExponent z + 1) := by
    rw [R.preConjugateExponent_succ hs]
    rfl
  rw [R.conjugate_dim, R.preConjugate_dim, hc, pow_succ']
  exact (Nat.mul_assoc _ _ _).symm

/-- Over the working field, the penultimate wrapping field has degree a power of two. -/
theorem preWrap_dim_over_working {z : List Bool} (hs : 0 < R.sizeBound z) :
    R.preWrap.dim z = 2 ^ (R.preConjugateExponent z + 1 + R.preWrapExponent z) *
        R.working.dim z := by
  rw [R.preWrap_dim, R.conjugate_dim_over_working hs, pow_add, R.preConjugateExponent_succ hs]
  exact (Nat.mul_left_comm _ _ _).trans (Nat.mul_assoc _ _ _).symm

/-- Over the working field, the wrapping field has degree the orbit length. -/
theorem wrap_dim_over_working {z : List Bool} (hs : 0 < R.sizeBound z) :
    R.wrap.dim z = R.orbit z * R.working.dim z := by
  have hq : R.orbit z = 2 ^ (R.preConjugateExponent z + 1 + R.preWrapExponent z + 1) := by
    rw [R.preWrapExponent_add hs]
    rfl
  rw [R.wrap_dim, R.preWrap_dim_over_working hs, hq, pow_succ']
  exact (Nat.mul_assoc _ _ _).symm

/-- Over the base field, the wrapping field has the total degree. -/
theorem wrap_dim_over_base {z : List Bool} (hs : 0 < R.sizeBound z) :
    R.wrap.dim z = R.totalDegree z * R.base.dim z := by
  rw [R.wrap_dim_over_working hs, R.working_dim]
  exact (Nat.mul_assoc _ _ _).symm

/-- At a valid table the working field has enough distinct nonzero trial scalars. -/
theorem workingCard_bound {z : List Bool} (hv : R.working.Valid z) :
    R.stretchLimit z ^ 2 + 2 ≤ Nat.card (R.working.code.K z) := by
  have hd := R.base.dim_pos z
  rw [R.working.card_code hv, R.working_dim, Nat.mul_comm (R.workingDegree z), pow_mul,
    show R.workingDegree z = foldedWorkingDegree (2 ^ R.base.dim z) (R.sizeBound z) (R.letters z)
      from foldedBinaryWorkingDegree_eq hd _ _]
  exact foldedWorkingDegree_large (Nat.one_lt_pow hd.ne' (by decide : 1 < (2 : ℕ))) _ _

/-- The coded choice of stretch generator has the required order. -/
theorem workingGammaCode_spec {z : List Bool} (hv : R.working.Valid z) :
    ∃ γ : R.working.code.K z,
      R.workingGammaCode z = R.working.code.enc z γ ∧ R.stretchLimit z < orderOf γ := by
  let F := R.working.code
  let m := R.stretchLimit z
  let x := R.working.trial hv
  let _ : Fintype (F.K z) := Fintype.ofEquiv _ (R.working.absoluteBasis hv).equivFun.toEquiv.symm
  have hm : m * m + 2 ≤ 2 ^ R.working.dim z := by
    simpa only [R.working.card_code hv, pow_two] using R.workingCard_bound hv
  have h0 : x 0 = 0 := by simp [x, FoldedFieldTable.trial, trialElt]
  have hPos (i : ℕ) (hi : i < m * m + 1) : x (i + 1) ≠ 0 := by
    intro he
    have hz : x (i + 1) = x 0 := he.trans h0.symm
    have hI := trialElt_inj (R.working.absoluteBasis hv)
      (show i + 1 < 2 ^ R.working.dim z by omega) (show 0 < 2 ^ R.working.dim z by positivity) hz
    omega
  have hInj : Function.Injective (fun i : Fin (m * m + 1) => x (i.val + 1)) := by
    intro i j he
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    have h := trialElt_inj (R.working.absoluteBasis hv)
      (show i.val + 1 < 2 ^ R.working.dim z by omega)
      (show j.val + 1 < 2 ^ R.working.dim z by omega) he
    omega
  let j := foldedOrderCodeIndex F z m (fun i => F.enc z (x i))
  have hj : m < orderOf (x (j + 1)) := (foldedOrderCode_spec F z m x hPos hInj).2
  have he : trialS 2 (R.working.dim z) = fun i => F.enc z (x i) :=
    funext (R.working.trial_enc hv)
  refine ⟨x (j + 1), ?_, hj⟩
  rw [workingGammaCode, he]
  rfl

end Counting.FoldedTupleShape
