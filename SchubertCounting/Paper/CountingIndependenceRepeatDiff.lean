module

public import SchubertCounting.Paper.CountingIndependenceRepeat
public import SchubertCounting.Paper.CountingIndependenceSpan

/-!
# The differential at a repeated scalar solution

At the repetition `p_h` of a scalar solution `p` in blocks of size `h` (`ChartPoint.repeatBlk`),
the linearized system of the three charts holds exactly when it holds entrywise at `p`
(`linTangent_repeatBlk_iff`): all coefficients are repeated scalars, which commute with taking
`(k, l)` entries. The differential `D` at `p` applied entrywise is `D` tensored with the
identity on `Mat_h` (`repeatDiff`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {R : Type*} [CommRing R] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

section Entries

variable (p : ChartPoint R n 1 a a' z) (h)

/-- The factor `T` of the repeated point is repeated. -/
@[simp] theorem repeatBlk_T : (p.repeatBlk h).T = p.T.map (blkScalar h) := rfl
/-- The factor `U` of the repeated point is repeated. -/
@[simp] theorem repeatBlk_U : (p.repeatBlk h).U = p.U.map (blkScalar h) := rfl
/-- The factor `V` of the repeated point is repeated. -/
@[simp] theorem repeatBlk_V : (p.repeatBlk h).V = p.V.map (blkScalar h) := rfl
/-- The factor `τ` of the repeated point is repeated. -/
@[simp] theorem repeatBlk_τ : (p.repeatBlk h).τ = p.τ.map (blkScalar h) := rfl
/-- The factor `b` of the repeated point is repeated. -/
@[simp] theorem repeatBlk_b : (p.repeatBlk h).b = p.b.map (blkScalar h) := rfl
/-- The factor `c` of the repeated point is repeated. -/
@[simp] theorem repeatBlk_c : (p.repeatBlk h).c = p.c.map (blkScalar h) := rfl

/-- The representative `gA` of the repeated point is repeated. -/
theorem repeatBlk_gA : (p.repeatBlk h).gA = p.gA.map (blkScalar h) :=
  (chartMatrix_map_hom (Q := Matrix (Fin 1) (Fin 1) R) (blkScalar h) _ _ _).symm

/-- The representative `gB` of the repeated point is repeated. -/
theorem repeatBlk_gB : (p.repeatBlk h).gB = p.gB.map (blkScalar h) :=
  (chartMatrix_map_hom (Q := Matrix (Fin 1) (Fin 1) R) (blkScalar h) _ _ _).symm

/-- The representative `gC` of the repeated point is repeated. -/
theorem repeatBlk_gC : (p.repeatBlk h).gC = p.gC.map (blkScalar h) :=
  (chartMatrix_map_hom (Q := Matrix (Fin 1) (Fin 1) R) (blkScalar h) _ _ _).symm

variable {h}

/-- Entries of a list commute with extension by zero. -/
theorem blkEntry_extend (k l : Fin h) (ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) :
    (fun j => blkEntry k l (outX ξ j)) = outX (fun i => blkEntry k l (ξ i)) ∧
      (fun j => blkEntry k l (outY ξ j)) = outY (fun i => blkEntry k l (ξ i)) ∧
      (fun j => blkEntry k l (outZ ξ j)) = outZ (fun i => blkEntry k l (ξ i)) := by
  refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩ <;>
    simp only [outX, outY, outZ] <;> split_ifs <;> simp

/-- The chart differential `δgA` at the repeated point, entrywise. -/
theorem repeatBlk_dA (k l : Fin h) (ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) :
    matEntry k l ((p.repeatBlk h).dA ξ) = p.dA fun i => blkEntry k l (ξ i) := by
  rw [ChartPoint.dA, ChartPoint.dA, ← (blkEntry_extend k l ξ).1]
  exact matEntry_chartDiff k l _ _ p.x _

/-- The chart differential `δgB` at the repeated point, entrywise. -/
theorem repeatBlk_dB (k l : Fin h) (ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) :
    matEntry k l ((p.repeatBlk h).dB ξ) = p.dB fun i => blkEntry k l (ξ i) := by
  rw [ChartPoint.dB, ChartPoint.dB, ← (blkEntry_extend k l ξ).2.1]
  exact matEntry_chartDiff k l _ _ p.y _

/-- The chart differential `δgC` at the repeated point, entrywise. -/
theorem repeatBlk_dC (k l : Fin h) (ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) :
    matEntry k l ((p.repeatBlk h).dC ξ) = p.dC fun i => blkEntry k l (ξ i) := by
  rw [ChartPoint.dC, ChartPoint.dC, ← (blkEntry_extend k l ξ).2.2]
  exact matEntry_chartDiff k l _ _ p.ζ _

/-- The variation `δτ` at the repeated point, entrywise. -/
theorem repeatBlk_dTau (k l : Fin h) (ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) :
    matEntry k l ((p.repeatBlk h).dTau ξ) = p.dTau fun i => blkEntry k l (ξ i) := by
  ext r c : 2
  by_cases hrc : r = c
  · subst hrc
    simp only [ChartPoint.dTau, matEntry_apply, Matrix.diagonal_apply_eq, repeatBlk_τ,
      Matrix.map_apply, blkEntry_mul_scalar]
  · simp [ChartPoint.dTau, Matrix.diagonal_apply_ne _ hrc]

end Entries

/-- Taking entries preserves zero patterns. -/
theorem matEntry_zero_pattern {P : Fin n → Fin n → Prop}
    {M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)} (hM : ∀ r c, P r c → M r c = 0)
    (k l : Fin h) : ∀ r c, P r c → matEntry k l M r c = 0 := fun r c hrc => by
  rw [matEntry_apply, hM r c hrc, map_zero]

/-- **The linearized system at a repeated scalar solution holds entrywise.** -/
theorem linTangent_repeatBlk_iff (p : ChartPoint R n 1 a a' z)
    {δT : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    {ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R} :
    LinTangent (p.repeatBlk h) δT ξ ↔
      ∀ k l, LinTangent p (matEntry k l δT) fun i => blkEntry k l (ξ i) := by
  have hP : (permBlock Fin.revPerm : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) =
      (permBlock Fin.revPerm).map (blkScalar (R := R) h) := (permBlock_map_hom _ _).symm
  constructor
  · rintro ⟨δb, δU, δV, δc, hb, hU, hV, hc, eP, eTh, eF⟩ k l
    refine ⟨matEntry k l δb, matEntry k l δU, matEntry k l δV, matEntry k l δc,
      matEntry_zero_pattern hb k l, matEntry_zero_pattern hU k l, matEntry_zero_pattern hV k l,
      matEntry_zero_pattern hc k l, ?_, ?_, ?_⟩
    · have e := congrArg (matEntry k l) eP
      simpa only [map_add, repeatBlk_T, repeatBlk_b, repeatBlk_gA, repeatBlk_gB,
        matEntry_mul_scalar, matEntry_scalar_mul, repeatBlk_dA, repeatBlk_dB] using e
    · have e := congrArg (matEntry k l) eTh
      simpa only [map_add, repeatBlk_U, repeatBlk_c, repeatBlk_gC, ← Matrix.map_mul,
        matEntry_mul_scalar, matEntry_scalar_mul, repeatBlk_dA, repeatBlk_dC] using e
    · rw [hP] at eF
      have e := congrArg (matEntry k l) eF
      simpa only [map_add, repeatBlk_U, repeatBlk_V, repeatBlk_τ, ← Matrix.map_mul,
        matEntry_mul_scalar, matEntry_scalar_mul, repeatBlk_dTau] using e
  · intro H
    choose δb δU δV δc hb hU hV hc eP eTh eF using H
    refine ⟨matOfEntries δb, matOfEntries δU, matOfEntries δV, matOfEntries δc,
      fun r c hrc => matOfEntries_apply_eq_zero fun k l => hb k l r c hrc,
      fun r c hrc => matOfEntries_apply_eq_zero fun k l => hU k l r c hrc,
      fun r c hrc => matOfEntries_apply_eq_zero fun k l => hV k l r c hrc,
      fun r c hrc => matOfEntries_apply_eq_zero fun k l => hc k l r c hrc, ?_, ?_, ?_⟩
    · refine matEntry_ext fun k l => ?_
      simpa only [map_add, repeatBlk_T, repeatBlk_b, repeatBlk_gA, repeatBlk_gB,
        matEntry_mul_scalar, matEntry_scalar_mul, repeatBlk_dA, repeatBlk_dB,
        matEntry_matOfEntries] using eP k l
    · refine matEntry_ext fun k l => ?_
      simpa only [map_add, repeatBlk_U, repeatBlk_c, repeatBlk_gC, ← Matrix.map_mul,
        matEntry_mul_scalar, matEntry_scalar_mul, repeatBlk_dA, repeatBlk_dC,
        matEntry_matOfEntries] using eTh k l
    · rw [hP]
      refine matEntry_ext fun k l => ?_
      simpa only [map_add, repeatBlk_U, repeatBlk_V, repeatBlk_τ, ← Matrix.map_mul,
        matEntry_mul_scalar, matEntry_scalar_mul, repeatBlk_dTau, matEntry_matOfEntries]
        using eF k l

/-- **`D` tensored with the identity on `Mat_h`**: `D` applied to the `(k, l)` entries. -/
def repeatDiff (h : ℕ) (D : Matrix (Fin n) (Fin n) (Matrix (Fin 1) (Fin 1) R) →
      Fin (outLen n a a' z) → Matrix (Fin 1) (Fin 1) R)
    (δT : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R :=
  fun j => blkOfEntries fun k l => D (matEntry k l δT) j

end Counting
